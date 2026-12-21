import Langlands.Endoscopy.Data.OutProof
import Langlands.Stabilization.Coefficient.Automorphisms
import Langlands.Stabilization.Coefficient.OuterProof
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Automorphism indices from central lifts and the outer kernel

A logarithm on a lattice quotient gives a connected family in the ambient centre.
Taking its finite norm bounds the index of the connected fixed centre times the
endoscopic dual. Baire's theorem then gives openness in the automorphism group.
-/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic Multiplicative
open scoped Pointwise

universe u

namespace AutoIndex

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

private theorem commutator {g : ComplexGL L.n} (hg : g ∈ D.aut) (x) (hx : x ∈ D.group) :
    x.1 * g * x.1⁻¹ * g⁻¹ ∈ D.dual := by
  let i := MonoidHom.inl (ComplexGL L.n) W
  have h := Subgroup.smul_mem_pointwise_smul x⁻¹ (ConjAct.toConjAct (i g)) D.group
    (D.group.inv_mem hx)
  rw [show ConjAct.toConjAct (i g) • D.group = D.group from hg.2.1,
    ConjAct.toConjAct_smul] at h
  have e : x * (i g * x⁻¹ * (i g)⁻¹) = i (x.1 * g * x.1⁻¹ * g⁻¹) := by
    ext <;> simp [i, mul_assoc]
  change i _ ∈ D.group
  rw [← e]
  exact D.group.mul_mem hx h

private theorem of_commutators {g : ComplexGL L.n} (hg : g ∈ L.dual)
    (hc : ∀ x ∈ D.group, x.1 * g * x.1⁻¹ * g⁻¹ ∈ D.dual)
    (hi : ∀ x ∈ D.group, x.1 * g⁻¹ * x.1⁻¹ * (g⁻¹)⁻¹ ∈ D.dual)
    (hs : g * D.s * g⁻¹ * D.s⁻¹ ∈ center L.toMatrixLGroup) : g ∈ D.aut := by
  let i := MonoidHom.inl (ComplexGL L.n) W
  have h {z : ComplexGL L.n} (hz : ∀ x ∈ D.group, x.1 * z * x.1⁻¹ * z⁻¹ ∈ D.dual)
      {x} (hx : x ∈ D.group) : i z * x * (i z)⁻¹ ∈ D.group := by
    have e : i (x.1 * z * x.1⁻¹ * z⁻¹) = x * (i z * x⁻¹ * (i z)⁻¹) := by
      ext <;> simp [i, mul_assoc]
    have h' : i (x.1 * z * x.1⁻¹ * z⁻¹) ∈ D.group := hz x hx
    rw [e, D.group.mul_mem_cancel_left hx] at h'
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using D.group.inv_mem h'
  refine ⟨hg, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.mem_normalizer_iff.mpr ?_),
    _, hs, (by group)⟩
  · intro x
    refine ⟨h hc, fun hx => ?_⟩
    change i g * x * (i g)⁻¹ ∈ D.group at hx
    have k := h hi hx
    rw [map_inv, inv_inv, mul_assoc (i g) x, inv_mul_cancel_left, inv_mul_cancel_right] at k
    exact k

private theorem twist_eq_s (A : GlobalData F D) (z : center L.toMatrixLGroup) :
    D.s * z.val * D.s⁻¹ = L.twist * z.val * L.twist⁻¹ := by
  obtain ⟨y, hy, _⟩ := A.twist z
  have h := Subgroup.mem_centralizer_iff.mp y.property.2 _ D.s_mem
  rw [hy] at h
  calc
    _ = (D.s * L.twist⁻¹) * (L.twist * z.val * L.twist⁻¹) * (D.s * L.twist⁻¹)⁻¹ := by group
    _ = _ := by rw [h, mul_inv_cancel_right]

private theorem central_iff (A : GlobalData F D) (z) (hz : z ∈ center L.toMatrixLGroup) :
    z ∈ centralLifts D ↔ ∀ x ∈ D.group, x.1 * z * x.1⁻¹ * z⁻¹ ∈ D.dual := by
  refine ⟨fun h => commutator D h.2, fun h => ⟨hz, of_commutators D hz.1 h ?_ ?_⟩⟩
  · intro x hx
    have hy := D.dual.inv_mem (h x hx)
    have e := Subgroup.mem_centralizer_iff.mp hz.2 _ (D.dual_le hy)
    convert hy using 1
    apply mul_left_cancel (a := z)
    rw [← e]
    group
  · obtain ⟨y, hy, _⟩ := A.twist ⟨z, hz⟩
    have e : D.s * z * D.s⁻¹ = y := (twist_eq_s D A ⟨z, hz⟩).trans hy.symm
    rw [show z * D.s * z⁻¹ * D.s⁻¹ = z * (D.s * z * D.s⁻¹)⁻¹ by group, e]
    exact (center L.toMatrixLGroup).mul_mem hz ((center L.toMatrixLGroup).inv_mem y.property)

private theorem fixed_le (A : GlobalData F D) : fixedG L ≤ centralLifts D := by
  intro z hz
  have h (x) (hx : x ∈ L.group) : x.1 * z = z * x.1 :=
    congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.2 x hx)
  have hZ : z ∈ center L.toMatrixLGroup :=
    ⟨hz.1, Subgroup.mem_centralizer_iff.mpr fun y hy => h (y, 1) hy⟩
  apply (central_iff D A z hZ).mpr
  intro x hx
  rw [h x (D.le hx), mul_inv_cancel_right, mul_inv_cancel]
  exact D.dual.one_mem

omit [TopologicalSpace W] in
private theorem dual_closed (h : L.toMatrixLGroup.Algebraic) :
    IsClosed (L.dual : Set (ComplexGL L.n)) := by
  let f := fun (x : ComplexGL L.n) (ij : Fin L.n × Fin L.n) => x.val ij.1 ij.2
  have hf : Continuous f := by
    refine continuous_pi fun ij => ?_
    have hval : Continuous (fun x : ComplexGL L.n => x.val) := Units.continuous_val
    exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp hval)
  have e : (L.dual : Set (ComplexGL L.n)) = ⋂ p : MvPolynomial (Fin L.n × Fin L.n) ℂ,
      ⋂ (_ : ∀ y ∈ L.dual, MvPolynomial.eval (f y) p = 0), {x | MvPolynomial.eval (f x) p = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun hx _ hp => hp x hx, h x⟩
  rw [e]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (p.continuous_eval.comp hf) continuous_const

private theorem endoscopic_closed (h : IsClosed (L.dual : Set (ComplexGL L.n))) :
    IsClosed (D.dual : Set (ComplexGL L.n)) := by
  have hc := h.inter (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul
    continuous_const) (f := fun g => D.s * g) (g := fun g => g * D.s))
  change IsClosed {g | MonoidHom.inl (ComplexGL L.n) W g ∈ D.group}
  rw [D.dual_eq, connectedComponentIn_eq_image (show (1 : ComplexGL L.n) ∈
    {g | g ∈ L.dual ∧ D.s * g = g * D.s} from ⟨L.dual.one_mem, by simp⟩)]
  exact hc.isClosedMap_subtype_val _ isClosed_connectedComponent

set_option maxHeartbeats 450000 in
private theorem aut_closed (h : IsClosed (L.dual : Set (ComplexGL L.n))) :
    IsClosed (D.aut : Set (ComplexGL L.n)) := by
  have hd := endoscopic_closed D h
  let S := ⋂ x ∈ D.group, {g : ComplexGL L.n | x.1 * g * x.1⁻¹ * g⁻¹ ∈ D.dual}
  have hS : IsClosed S := by
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact hd.preimage (f := fun g => x.1 * g * x.1⁻¹ * g⁻¹) (by fun_prop)
  have hZ : IsClosed (center L.toMatrixLGroup : Set (ComplexGL L.n)) :=
    h.inter (Set.isClosed_centralizer _)
  have e : (D.aut : Set (ComplexGL L.n)) = (L.dual : Set (ComplexGL L.n)) ∩ S ∩ (Inv.inv ⁻¹' S) ∩
      (fun g => g * D.s * g⁻¹ * D.s⁻¹) ⁻¹' (center L.toMatrixLGroup : Set (ComplexGL L.n)) := by
    ext g
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq,
      SetLike.mem_coe]
    refine ⟨fun hg => ⟨⟨⟨hg.1, commutator D hg⟩, commutator D (D.aut.inv_mem hg)⟩, ?_⟩,
      fun hg => of_commutators D hg.1.1.1 hg.1.1.2 hg.1.2 hg.2⟩
    obtain ⟨z, hz, he⟩ := hg.2.2
    rwa [he, mul_inv_cancel_right]
  rw [e]
  exact ((h.inter hS).inter (hS.preimage continuous_inv)).inter (hZ.preimage
    (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const))

omit [TopologicalSpace W] in
private theorem fixed_closed (h : IsClosed (L.dual : Set (ComplexGL L.n))) :
    IsClosed (fixedG L : Set (ComplexGL L.n)) := by
  have e : (fixedG L : Set (ComplexGL L.n)) = (L.dual : Set (ComplexGL L.n)) ∩
      ⋂ x ∈ L.group, {z | x.1 * z = z * x.1} := by
    ext z
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun hz => ⟨hz.1, fun x hx => congrArg Prod.fst
      (Subgroup.mem_centralizer_iff.mp hz.2 x hx)⟩, fun hz => ⟨hz.1, ?_⟩⟩
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    exact Prod.ext (hz.2 x hx) (by simp)
  rw [e]
  exact h.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))

section Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem neutral_le (U : Subgroup G) : neutral U ≤ U := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Baire applied to compact pieces of all translates of a finite-index subgroup. -/
private theorem open_range [BaireSpace G] [T2Space G] (S : Subgroup G) (hs : S.index ≠ 0)
    {E : Type} [TopologicalSpace E] [SigmaCompactSpace E] (f : E → G)
    (hf : Continuous f) (he : Set.range f = (S : Set G)) : IsOpen (S : Set G) := by
  have : Finite (G ⧸ S) := Subgroup.index_ne_zero_iff_finite.mp hs
  let B := fun p : (G ⧸ S) × ℕ => (fun e => p.1.out * f e) '' compactCovering E p.2
  have hc (p) : IsClosed (B p) := ((isCompact_compactCovering E p.2).image
    (continuous_const.mul hf)).isClosed
  have ht : ⋃ p, B p = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro g
    let q : G ⧸ S := g
    have h : q.out⁻¹ * g ∈ S := QuotientGroup.eq.mp (Quotient.out_eq q)
    obtain ⟨e, he'⟩ := (show q.out⁻¹ * g ∈ Set.range f by rw [he]; exact h)
    obtain ⟨n, hn⟩ := exists_mem_compactCovering e
    exact Set.mem_iUnion.mpr
      ⟨(q, n), e, hn, (congrArg (q.out * ·) he').trans (mul_inv_cancel_left _ _)⟩
  obtain ⟨⟨q, n⟩, g, hg⟩ := nonempty_interior_of_iUnion_of_closed hc ht
  refine S.isOpen_of_mem_nhds (g := q.out⁻¹ * g) (Filter.mem_of_superset
    ((isOpenMap_mul_left q.out⁻¹).image_mem_nhds (mem_interior_iff_mem_nhds.mp hg)) ?_)
  rintro _ ⟨_, ⟨e, _, rfl⟩, rfl⟩
  change q.out⁻¹ * (q.out * f e) ∈ (S : Set G)
  rw [inv_mul_cancel_left, ← he]
  exact Set.mem_range_self e

variable {H U A X : Subgroup G}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem decompose [hn : (H.subgroupOf A).Normal] (ha : H ≤ A) (hu : U ≤ A)
    {x : G} (hx : x ∈ H ⊔ U) : ∃ y ∈ H, ∃ z ∈ U, y * z = x := by
  have h : (⟨x, sup_le ha hu hx⟩ : A) ∈ (H ⊔ U).subgroupOf A := hx
  rw [Subgroup.subgroupOf_sup ha hu, Subgroup.mem_sup_of_normal_left] at h
  obtain ⟨y, hy, z, hz, he⟩ := h
  exact ⟨y, hy, z, hz, congrArg Subtype.val he⟩

private theorem open_product [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [hn : (H.subgroupOf A).Normal] (ha : H ≤ A) (hu : U ≤ A) (hc : IsClosed (H : Set G))
    (ht : IsClosed (U : Set G)) (hac : IsClosed (A : Set G))
    (hi : (H ⊔ neutral U).relIndex A ≠ 0) :
    IsOpen (((H ⊔ neutral U).subgroupOf A) : Set A) := by
  have : LocallyCompactSpace A := hac.locallyCompactSpace
  have : SigmaCompactSpace H := hc.sigmaCompactSpace
  have : SigmaCompactSpace U := ht.sigmaCompactSpace
  have : SigmaCompactSpace (Subgroup.connectedComponentOfOne U) :=
    (isClosed_connectedComponent (x := (1 : U))).sigmaCompactSpace
  let f : H × (Subgroup.connectedComponentOfOne U) → A := fun p =>
    ⟨p.1.val * p.2.val.val, A.mul_mem (ha p.1.property) (hu p.2.val.property)⟩
  refine open_range _ hi f ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)) |>.subtype_mk _) ?_
  ext x
  constructor
  · rintro ⟨⟨y,z⟩, rfl⟩
    exact Subgroup.mul_mem_sup y.property (show z.val.val ∈ neutral U from ⟨_, z.property, rfl⟩)
  · intro hx
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, he⟩ := decompose ha ((neutral_le U).trans hu)
      (show x.val ∈ H ⊔ neutral U from hx)
    exact ⟨(⟨y,hy⟩, ⟨z,hz⟩), Subtype.ext he⟩

/-- Pull the open subgroup back to `X` and pass to its quotient by `X ∩ H`. -/
private theorem quotient_component [(H.subgroupOf A).Normal] (ha : H ≤ A)
    (hu : U ≤ X) (hx : X ≤ A) (N : Subgroup X) [N.Normal] (hn : ∀ x : X, x ∈ N ↔ x.val ∈ H)
    (ho : IsOpen (((H ⊔ neutral U).subgroupOf A) : Set A)) :
    (∀ x : X, QuotientGroup.mk' N x ∈ Subgroup.connectedComponentOfOne (X ⧸ N) ↔
      x.val ∈ H ⊔ neutral U) ∧ componentOrder (X ⧸ N) = (H ⊔ neutral U).relIndex X := by
  let S := (H ⊔ neutral U).subgroupOf X
  let q := QuotientGroup.mk' N
  have hop : IsOpen (S : Set X) := ho.preimage (show Continuous (Subgroup.inclusion hx) from
    continuous_subtype_val.subtype_mk _)
  have hq : IsOpen (S.map q : Set (X ⧸ N)) := QuotientGroup.isOpenMap_coe _ hop
  have hs : S.map q = Subgroup.connectedComponentOfOne (X ⧸ N) := by
    refine le_antisymm ?_ (IsClopen.connectedComponent_subset
      ⟨(S.map q).isClosed_of_isOpen hq, hq⟩ (S.map q).one_mem)
    rintro _ ⟨x, h, rfl⟩
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, he⟩ := decompose ha ((neutral_le U).trans (hu.trans hx))
      (show x.val ∈ H ⊔ neutral U from h)
    let f := q.comp (Subgroup.inclusion hu)
    have hf : Continuous f := (QuotientGroup.isQuotientMap_mk N).continuous.comp
      (show Continuous (Subgroup.inclusion hu) from continuous_subtype_val.subtype_mk _)
    have heq : q x = f z := by
      apply QuotientGroup.eq.mpr
      rw [hn]
      change x.val⁻¹ * z.val ∈ H
      change y * z.val = x.val at he
      rw [← he, mul_inv_rev]
      have h' := (inferInstance : (H.subgroupOf A).Normal).conj_mem
        (⟨y⁻¹, ha (H.inv_mem hy)⟩ : A) (H.inv_mem hy) (⟨z.val, hx (hu z.property)⟩ : A)⁻¹
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using h'
    rw [heq]
    have hfz := hf.image_connectedComponent_subset 1 ⟨z, hz, rfl⟩
    rw [map_one] at hfz
    exact hfz
  have hk : q.ker ≤ S := by
    intro x hx'
    have h : x ∈ N := (QuotientGroup.eq_one_iff x).mp hx'
    exact (show x.val ∈ H ⊔ neutral U from (show H ≤ H ⊔ neutral U from le_sup_left) ((hn x).mp h))
  have he : (Subgroup.connectedComponentOfOne (X ⧸ N)).comap q = S := by
    rw [← hs, Subgroup.comap_map_eq, sup_eq_left.mpr hk]
  refine ⟨fun x => show x ∈ (Subgroup.connectedComponentOfOne (X ⧸ N)).comap q ↔ x ∈ S by
    rw [he], ?_⟩
  unfold componentOrder
  rw [← Subgroup.index_comap_of_surjective _ (show Function.Surjective q from
    QuotientGroup.mk'_surjective N), he]
  rfl

end Topology

section Characters

variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M]

/-- A uniform power kills the obstruction to taking a logarithm on the lattice quotient. -/
private theorem uniform_log (S : Set M) :
    ∃ t : ℕ, 0 < t ∧ ∀ χ : Multiplicative M →* ℂˣ, (∀ m ∈ S, χ (ofAdd m) = 1) →
      ∃ l : M →ₗ[ℤ] ℂ, (∀ m ∈ S, l m = 0) ∧
        ∀ m, Complex.exp (l m) = (χ (ofAdd m) : ℂ) ^ t := by
  let P := Submodule.span ℤ S
  let T := Submodule.torsion ℤ (M ⧸ P)
  have : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  refine ⟨Nat.card T, Nat.card_pos, fun χ hχ => ?_⟩
  let f := χ.toAdditiveRight.toIntLinearMap
  have hP : P ≤ LinearMap.ker f :=
    Submodule.span_le.mpr fun m hm => congrArg Additive.ofMul (hχ m hm)
  let ψ := (P.liftQ f hP).toAddMonoidHom.toMultiplicativeLeft
  have ht (u : T) : (ψ ^ Nat.card T) (ofAdd u.val) = 1 := by
    have hu : Nat.card T • u.val = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := u))
    rw [MonoidHom.pow_apply, ← map_pow, ← ofAdd_nsmul, hu, ofAdd_zero, map_one]
  let g := (ψ ^ Nat.card T).toAdditiveRight.toIntLinearMap
  have hg : T ≤ LinearMap.ker g := fun x hx => congrArg Additive.ofMul (ht ⟨x, hx⟩)
  let E := Complex.expMonoidHom.toHomUnits.toAdditiveRight.toIntLinearMap
  have hE : Function.Surjective E := fun z => ⟨Complex.log z.toMul.val,
    congrArg Additive.ofMul (Units.ext (Complex.exp_log z.toMul.ne_zero))⟩
  obtain ⟨b, hb⟩ := Module.projective_lifting_property E (T.liftQ g hg) hE
  let l := b.comp T.mkQ
  have hl (x) : Complex.exp (l x) = ((ψ ^ Nat.card T) (ofAdd x) : ℂ) :=
    congrArg (fun z : Additive ℂˣ => z.toMul.val) (LinearMap.congr_fun hb (T.mkQ x))
  refine ⟨l.comp P.mkQ, fun m hm => ?_, fun m => ?_⟩
  · have he : P.mkQ m = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span hm)
    rw [LinearMap.comp_apply, he, map_zero]
  · rw [LinearMap.comp_apply, hl, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    rfl

private theorem finite_torsion (t : ℕ) (ht : 0 < t) :
    Finite {χ : Multiplicative M →* ℂˣ // χ ^ t = 1} := by
  have : NeZero t := ⟨ht.ne'⟩
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := M)
  let f : {χ : Multiplicative M →* ℂˣ // χ ^ t = 1} → (Fin n → rootsOfUnity t ℂ) :=
    fun χ i => ⟨χ.val (ofAdd (s i)), (mem_rootsOfUnity t _).mpr
      ((MonoidHom.pow_apply χ.val t _).symm.trans (DFunLike.congr_fun χ.property _))⟩
  refine Finite.of_injective f fun χ ψ h => Subtype.ext ?_
  have he : χ.val.toAdditiveRight.toIntLinearMap = ψ.val.toAdditiveRight.toIntLinearMap :=
    LinearMap.ext_on_range hs fun i => congrArg (fun v : rootsOfUnity t ℂ => Additive.ofMul v.val)
      (congrFun h i)
  exact MonoidHom.ext fun m => congrArg Additive.toMul (LinearMap.congr_fun he m.toAdd)

end Characters

variable {D} (A : GlobalData F D)

private theorem paths (S : Set A.G.M) :
    ∃ t : ℕ, 0 < t ∧ ∀ z : center L.toMatrixLGroup, (∀ m ∈ S, A.G.eval z (ofAdd m) = 1) →
      ∀ n : ℕ, 0 < n → ∃ y : ℂ → center L.toMatrixLGroup, Continuous y ∧ y 0 = 1 ∧
        y 1 ^ n = z ^ t ∧ ∀ w m, m ∈ S → A.G.eval (y w) (ofAdd m) = 1 := by
  obtain ⟨t, ht, h⟩ := uniform_log S
  refine ⟨t, ht, fun z hz n hn => ?_⟩
  obtain ⟨l, hl, he⟩ := h (A.G.eval z) hz
  let y : ℂ → center L.toMatrixLGroup := fun w => A.G.eval.symm
    (Complex.expMonoidHom.toHomUnits.comp ((w / n) • l).toAddMonoidHom.toMultiplicative)
  have hy (w : ℂ) (m : A.G.M) :
      (A.G.eval (y w) (ofAdd m) : ℂ) = Complex.exp (w / n * l m) := by
    unfold y
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨y, A.G.inducing.continuous_iff.mpr ?_, A.G.eval.injective ?_,
    A.G.eval.injective ?_, fun w m hm => Units.ext ?_⟩
  · refine continuous_pi fun m => Units.isEmbedding_val₀.continuous_iff.mpr ?_
    change Continuous (fun w => (A.G.eval (y w) (ofAdd m) : ℂ))
    simp_rw [hy]
    fun_prop
  · rw [map_one]
    apply MonoidHom.ext
    intro m
    apply Units.ext
    change (A.G.eval (y 0) (ofAdd m.toAdd) : ℂ) = 1
    rw [hy, zero_div, zero_mul, Complex.exp_zero]
  · rw [map_pow, map_pow]
    apply MonoidHom.ext
    intro m
    apply Units.ext
    change (A.G.eval (y 1) (ofAdd m.toAdd) : ℂ) ^ n = (A.G.eval z (ofAdd m.toAdd) : ℂ) ^ t
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hy, ← Complex.exp_nat_mul, ← mul_assoc, mul_one_div_cancel hn', one_mul, he]
  · rw [hy, hl m hm, mul_zero, Complex.exp_zero]
    rfl

private theorem conjugate_eval (x) (hx : x ∈ L.group) (z : center L.toMatrixLGroup) :
    ∃ y : center L.toMatrixLGroup, y.val = x.1 * z.val * x.1⁻¹ ∧
      ∀ m, A.G.eval y (ofAdd m) = A.G.eval z (ofAdd (A.G.ρ (A.projection x.2⁻¹) m)) := by
  obtain ⟨y, hy, h⟩ := A.G.action x hx z
  refine ⟨y, hy, fun m => ?_⟩
  have he := h (A.G.ρ (A.projection x.2⁻¹) m)
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one] at he
  exact he

/-- The equations say that each commutator with a lift commutes with the twisted element. -/
private theorem equations : ∃ S : Set A.G.M, ∀ z : center L.toMatrixLGroup,
    (∀ m ∈ S, A.G.eval z (ofAdd m) = 1) ↔ ∀ x ∈ D.group,
      D.s * (x.1 * z.val * x.1⁻¹ * z.val⁻¹) = (x.1 * z.val * x.1⁻¹ * z.val⁻¹) * D.s := by
  let r := fun (x : D.group) (m : A.G.M) => A.G.ρ (A.projection x.val.2⁻¹) m - m
  refine ⟨Set.range (fun p : D.group × A.G.M => r p.1 (A.pull p.2) - r p.1 p.2), fun z => ?_⟩
  have aux (x : D.group) :
      (∀ m, A.G.eval z (ofAdd (r x (A.pull m) - r x m)) = 1) ↔
      D.s * (x.val.1 * z.val * x.val.1⁻¹ * z.val⁻¹) =
        (x.val.1 * z.val * x.val.1⁻¹ * z.val⁻¹) * D.s := by
    obtain ⟨y, hy, he⟩ := conjugate_eval A x.val (D.le x.property) z
    let c := y / z
    have hc : c.val = x.val.1 * z.val * x.val.1⁻¹ * z.val⁻¹ := by
      change y.val / z.val = _
      rw [div_eq_mul_inv, hy]
    have hv (m) : A.G.eval c (ofAdd m) = A.G.eval z (ofAdd (r x m)) := by
      unfold c r
      rw [map_div, MonoidHom.div_apply, he, ofAdd_sub, map_div]
    obtain ⟨b, hb, hb'⟩ := A.twist c
    rw [← hc, ← mul_inv_eq_iff_eq_mul, twist_eq_s D A c, ← hb,
      ← Subtype.ext_iff, ← A.G.eval.injective.eq_iff, DFunLike.ext_iff]
    simp only [ofAdd_sub, map_div, div_eq_one]
    constructor
    · intro h m
      change A.G.eval b (ofAdd m.toAdd) = A.G.eval c (ofAdd m.toAdd)
      rw [hb', hv, hv]
      exact h _
    · intro h m
      have ht := h (ofAdd m)
      rw [hb', hv, hv] at ht
      exact ht
  refine ⟨fun h x hx => (aux ⟨x,hx⟩).mp (fun m => h _ ⟨(⟨x,hx⟩,m), rfl⟩), ?_⟩
  rintro h _ ⟨⟨x,m⟩, rfl⟩
  exact (aux x).mpr (h _ x.property) m

private theorem finite_action :
    ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (c : Q → W),
    ∀ w : W, ∃ e : Q ≃ Q, ∀ q, A.G.ρ (A.projection (c q * w)) = A.G.ρ (A.projection (c (e q))) := by
  classical
  let K := A.G.ρ.ker
  let f := (QuotientGroup.mk' K).comp A.projection
  have : Finite (Gal(AlgebraicClosure F/F) ⧸ K) := Subgroup.quotient_finite_of_isOpen K A.G.smooth
  have : Finite (W ⧸ f.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective f)
  let p := QuotientGroup.mk' f.ker
  refine ⟨W ⧸ f.ker, Fintype.ofFinite _, inferInstance, Quotient.out, fun w =>
    ⟨Equiv.mulRight (p w), fun q => ?_⟩⟩
  have he : p (q.out * w) = p (q * p w).out := by
    rw [map_mul, show p q.out = q from Quotient.out_eq q, show p (q * p w).out = q * p w from
      Quotient.out_eq _]
  have h' : f (q.out * w) = f (q * p w).out := congrArg (QuotientGroup.kerLift f) he
  have hk : (A.projection (q.out * w))⁻¹ * A.projection (q * p w).out ∈ K := QuotientGroup.eq.mp h'
  have hρ : A.G.ρ ((A.projection (q.out * w))⁻¹ * A.projection (q * p w).out) = 1 := hk
  change _ = A.G.ρ (A.projection (q * p w).out)
  rw [← mul_one (A.G.ρ (A.projection (q.out * w))), ← hρ, ← map_mul, mul_inv_cancel_left]

private theorem fixed_of_eval (z : center L.toMatrixLGroup)
    (h : ∀ w m, A.G.eval z (ofAdd (A.G.ρ (A.projection w) m)) = A.G.eval z (ofAdd m)) :
    z.val ∈ fixedG L := by
  refine ⟨z.property.1, Subgroup.mem_centralizer_iff.mpr fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := conjugate_eval A x hx z
  have heq : y = z := A.G.eval.injective (MonoidHom.ext fun m =>
    (he m.toAdd).trans (h _ _))
  rw [heq] at hy
  exact Prod.ext (mul_inv_eq_iff_eq_mul.mp hy.symm) (by simp)

include A in
private theorem path_commutator {y : ℂ → center L.toMatrixLGroup} (hy : Continuous y)
    (h0 : y 0 = 1) (hc : ∀ w x, x ∈ D.group → D.s * (x.1 * (y w).val * x.1⁻¹ * (y w).val⁻¹) =
      (x.1 * (y w).val * x.1⁻¹ * (y w).val⁻¹) * D.s) (x) (hx : x ∈ D.group) :
    x.1 * (y 1).val * x.1⁻¹ * (y 1).val⁻¹ ∈ D.dual := by
  have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  let f := fun w => x.1 * (y w).val * x.1⁻¹ * (y w).val⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : (1 : ComplexGL L.n) ∈ Set.range f := ⟨0, by simp [f, h0]⟩
  apply D.mem_dual_iff.mpr
  refine (isPreconnected_range hf).subset_connectedComponentIn h1 ?_ (Set.mem_range_self 1)
  rintro _ ⟨w, rfl⟩
  obtain ⟨v, hv, _⟩ := A.G.action x (D.le hx) (y w)
  exact ⟨L.dual.mul_mem (hv ▸ v.property.1) (L.dual.inv_mem (y w).property.1), hc w x hx⟩

/-- Along a family through one satisfying the equations, the finite norm belongs to
    the connected fixed centre. Its ratio with the corresponding power lies in the dual. -/
private theorem path_power {Q : Type u} [Fintype Q] (c : Q → W)
    (hc : ∀ w : W, ∃ e : Q ≃ Q, ∀ q, A.G.ρ (A.projection (c q * w)) = A.G.ρ (A.projection (c (e q))))
    {y : ℂ → center L.toMatrixLGroup} (hy : Continuous y) (h0 : y 0 = 1)
    (h : ∀ w x, x ∈ D.group → D.s * (x.1 * (y w).val * x.1⁻¹ * (y w).val⁻¹) =
      (x.1 * (y w).val * x.1⁻¹ * (y w).val⁻¹) * D.s) :
    (y 1).val ^ Fintype.card Q ∈ D.dual ⊔ neutral (fixedG L) := by
  classical
  let Z := center L.toMatrixLGroup
  let : CommGroup Z := { (inferInstance : Group Z) with
    mul_comm := fun z w => Subtype.ext (Subgroup.mem_centralizer_iff.mp w.property.2 _ z.property.1) }
  obtain ⟨b, _, hb⟩ := D.split
  let x := fun q => b (c q)⁻¹
  have hx (q) : x q ∈ D.group := (hb _).1
  choose v hv he using fun q w => conjugate_eval A (x q) (D.le (hx q)) (y w)
  have hv' (q w m) : A.G.eval (v q w) (ofAdd m) =
      A.G.eval (y w) (ofAdd (A.G.ρ (A.projection (c q)) m)) := by
    rw [he, show (x q).2 = (c q)⁻¹ from (hb _).2, inv_inv]
  let N := fun w => ∏ q, v q w
  have hN (w) : (N w).val ∈ fixedG L := by
    apply fixed_of_eval A
    intro u m
    obtain ⟨e, he'⟩ := hc u
    unfold N
    rw [map_prod, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
    refine Fintype.prod_equiv e _ _ fun q => ?_
    rw [hv', hv', ← Module.End.mul_apply, ← map_mul, ← map_mul, he']
  have hcont : Continuous N := by
    refine continuous_finsetProd _ fun q _ => continuous_induced_rng.mpr ?_
    change Continuous (fun w => (v q w).val)
    simp_rw [hv]
    fun_prop
  have hzero : N 0 = 1 := by
    refine Finset.prod_eq_one fun q _ => Subtype.ext ?_
    rw [hv, h0]
    simp
  have : PreconnectedSpace ℂ := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  have hn : (N 1).val ∈ neutral (fixedG L) := by
    let f := fun w => (⟨(N w).val, hN w⟩ : fixedG L)
    have hf : Continuous f := (continuous_subtype_val.comp hcont).subtype_mk _
    have hf0 : f 0 = 1 := Subtype.ext (by change (N 0).val = 1; rw [hzero]; rfl)
    exact ⟨f 1, (isPreconnected_range hf).subset_connectedComponent ⟨0, hf0⟩ ⟨1, rfl⟩, rfl⟩
  have hd : N 1 / (y 1 ^ Fintype.card Q) ∈ D.dual.subgroupOf Z := by
    have heq : N 1 / (y 1 ^ Fintype.card Q) = ∏ q, v q 1 / y 1 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    rw [heq]
    refine Subgroup.prod_mem _ fun q _ => ?_
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_div, div_eq_mul_inv, hv]
    exact path_commutator A hy h0 h _ (hx q)
  have h' := D.dual.inv_mem (Subgroup.mem_subgroupOf.mp hd)
  simpa only [Subgroup.coe_div, Subgroup.coe_pow, inv_div, div_mul_cancel] using
    (Subgroup.mul_mem_sup h' hn)

include A in
private theorem central_index : (D.dual ⊔ neutral (fixedG L)).relIndex (centralLifts D) ≠ 0 := by
  classical
  let Z := center L.toMatrixLGroup
  let R := D.dual ⊔ neutral (fixedG L)
  let C := centralLifts D
  obtain ⟨Q, iQ, hQ, c, hc⟩ := finite_action A
  let n := Fintype.card Q
  obtain ⟨S, hs⟩ := equations A
  obtain ⟨t, ht, hp⟩ := paths A S
  have rep (x : C) : ∃ r : Z, r ^ t = 1 ∧ r.val⁻¹ * x.val ∈ R := by
    let z : Z := ⟨x.val, x.property.1⟩
    have hz := (hs z).mpr (fun g hg => D.commute_s_of_mem_dual (commutator D x.property.2 g hg))
    obtain ⟨y, hy, h0, hy', he⟩ := hp z hz (n * t) (Nat.mul_pos Fintype.card_pos ht)
    have hR := path_power A c hc hy h0 (fun w => (hs (y w)).mp (he w))
    refine ⟨z * (y 1 ^ n)⁻¹, ?_, ?_⟩
    · have hcomm : Commute z (y 1 ^ n)⁻¹ := Subtype.ext
        (Subgroup.mem_centralizer_iff.mp ((y 1 ^ n)⁻¹ : Z).property.2 _ z.property.1)
      rw [hcomm.mul_pow, inv_pow, ← pow_mul, hy', mul_inv_cancel]
    · change (z.val * (y 1 ^ n).val⁻¹)⁻¹ * z.val ∈ R
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right, Subgroup.coe_pow]
      exact hR
  choose r hr hr' using rep
  have := finite_torsion (M := A.G.M) t ht
  let f : (C ⧸ R.subgroupOf C) → {χ : Multiplicative A.G.M →* ℂˣ // χ ^ t = 1} :=
    fun q => ⟨A.G.eval (r q.out), by rw [← map_pow A.G.eval, hr, map_one]⟩
  apply Subgroup.index_ne_zero_iff_finite.mpr
  refine Finite.of_injective f fun q p he => ?_
  have e : r q.out = r p.out := A.G.eval.injective (congrArg Subtype.val he)
  have hq := hr' q.out
  rw [e] at hq
  have h : q.out⁻¹ * p.out ∈ R.subgroupOf C := by
    change q.out.val⁻¹ * p.out.val ∈ R
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      R.mul_mem (R.inv_mem hq) (hr' p.out)
  exact (Quotient.out_eq q).symm.trans ((QuotientGroup.eq.mpr h).trans (Quotient.out_eq p))

private theorem central_normal {T : Subgroup (ComplexGL L.n)} (ht : T ≤ centralLifts D) :
    (T.subgroupOf D.aut).Normal := by
  apply Subgroup.normal_of_le_center
  intro z hz
  exact Subgroup.mem_center_iff.mpr fun x => Subtype.ext
    (Subgroup.mem_centralizer_iff.mp (ht hz).1.2 _ x.property.1)

private theorem kernel_index (hk : D.outKernel = D.dual ⊔ centralLifts D)
    (hu : fixedG L ≤ centralLifts D) :
    (D.dual ⊔ neutral (fixedG L)).relIndex D.outKernel =
      (D.dual ⊔ neutral (fixedG L)).relIndex (centralLifts D) := by
  let R := D.dual ⊔ neutral (fixedG L)
  have hc : centralLifts D ≤ D.aut := inf_le_right
  have hnu := (neutral_le (fixedG L)).trans hu
  have hn : (R.subgroupOf D.aut).Normal := by
    unfold R
    rw [Subgroup.subgroupOf_sup D.dual_le_aut (hnu.trans hc)]
    have := central_normal hnu
    exact Subgroup.sup_normal _ _
  have hR : R ≤ D.aut := sup_le D.dual_le_aut (hnu.trans hc)
  have he : D.outKernel = R ⊔ centralLifts D := by
    unfold R
    rw [hk, sup_assoc, sup_eq_right.mpr hnu]
  change R.relIndex _ = R.relIndex _
  rw [← Subgroup.relIndex_subgroupOf D.outKernel_le_aut, he,
    Subgroup.subgroupOf_sup hR hc, Subgroup.relIndex_sup_left, Subgroup.relIndex_subgroupOf hc]

private theorem indices (hk : OutKernelStatement.{u}) :
    AutomorphismIndicesStatement.{u} := by
  intro W _ _ F _ _ L a D A hL hT
  let R := D.dual ⊔ neutral (fixedG L)
  let B := D.dual ⊔ fixedG L
  have hK : D.outKernel = D.dual ⊔ centralLifts D := hk L a D hL
  have ho := (outerFinite D hT).1
  have hu := fixed_le D A
  have hc : centralLifts D ≤ D.aut := inf_le_right
  have hB : B ≤ D.outKernel := hK.symm ▸ sup_le_sup_left hu _
  have hR : R ≤ B := sup_le_sup_left (neutral_le _) _
  have he : R.relIndex D.outKernel = R.relIndex (centralLifts D) := kernel_index hK hu
  have h₁ : R.relIndex D.outKernel ≠ 0 := he.symm ▸ central_index A
  have h₂ : R.relIndex D.aut = R.relIndex D.outKernel * Nat.card D.Out :=
    (Subgroup.relIndex_mul_relIndex _ _ _ (hR.trans hB) D.outKernel_le_aut).symm
  have h₃ : R.relIndex D.aut ≠ 0 := h₂.symm ▸ mul_ne_zero h₁ Nat.card_pos.ne'
  have : LocallyCompactSpace (Matrix (Fin L.n) (Fin L.n) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin L.n → Fin L.n → ℂ))
  have : SigmaCompactSpace (Matrix (Fin L.n) (Fin L.n) ℂ) :=
    inferInstanceAs (SigmaCompactSpace (Fin L.n → Fin L.n → ℂ))
  have : SigmaCompactSpace (Matrix (Fin L.n) (Fin L.n) ℂ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : LocallyCompactSpace (ComplexGL L.n) :=
    Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SigmaCompactSpace (ComplexGL L.n) :=
    Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  have hcl := dual_closed (L := L) hL.1
  have hop := open_product D.dual_le_aut (hu.trans hc) (endoscopic_closed D hcl)
    (fixed_closed hcl) (aut_closed D hcl) h₃
  obtain ⟨hh, ha⟩ := quotient_component D.dual_le_aut (hu.trans hc) le_rfl
    (D.dual.subgroupOf D.aut) (fun _ => Iff.rfl) hop
  have hq : componentOrder (centralQuotient D) = R.relIndex D.outKernel := by
    refine Eq.trans (quotient_component D.dual_le_aut hu hc (centralMap D).ker ?_ hop).2 he.symm
    intro x
    exact QuotientGroup.eq_one_iff (Subgroup.inclusion hc x)
  refine ⟨central_iff D A, hh, ha, hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ho⟩
  · rw [ha, hq]
    exact h₂
  · exact ha.trans (Subgroup.relIndex_mul_relIndex _ _ _ hR (hB.trans D.outKernel_le_aut)).symm
  · exact (Subgroup.relIndex_mul_relIndex _ _ _ hB D.outKernel_le_aut).symm
  · exact ha.symm ▸ Nat.pos_of_ne_zero h₃
  · exact hq.symm ▸ Nat.pos_of_ne_zero h₁
  · exact Nat.pos_of_ne_zero fun h => h₃ (Subgroup.relIndex_eq_zero_of_le_left hR h)
  · exact Nat.pos_of_ne_zero fun h => h₁ (Subgroup.relIndex_eq_zero_of_le_left hR h)

end AutoIndex

/-- The automorphism and central component orders and their index formulas. -/
theorem automorphismIndices : AutomorphismIndicesStatement.{u} :=
  AutoIndex.indices outKernel_eq

end Langlands.Stabilization.Coefficient
