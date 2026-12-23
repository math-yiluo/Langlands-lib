import Langlands.Stabilization.Elliptic.PairExtension
import Langlands.Stabilization.Elliptic.KottwitzBoundaryProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Analysis.Matrix.Normed

/-! # Constructing the elliptic Galois extension -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data Endoscopy.LocalDuality
open KottwitzBoundaryProof Multiplicative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace PairLift

section Closedness

open scoped Matrix.Norms.Operator

/-- A matrix homomorphism from a profinite group is trivial on an open subgroup.
On a small compact subgroup maximize the distance from the identity and compare
an element realizing the maximum with its square. -/
private theorem open_trivial {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [ZeroDimensionalSpace P] {n : ℕ}
    (s : P →* ComplexGL n) (hs : Continuous s) :
    ∃ U : Subgroup P, IsOpen (U : Set P) ∧ ∀ x ∈ U, s x = 1 := by
  let f : P → ℝ := fun x => ‖(s x).val - 1‖
  have hf : Continuous f := ((Units.continuous_val.comp hs).sub continuous_const).norm
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_lt hf (continuous_const (y := (1 : ℝ)))) (show f 1 < 1 by simp [f])
  obtain ⟨x, hx, hm⟩ := U.toOpenSubgroup.isClosed.isCompact.exists_isMaxOn
    ⟨1, U.one_mem⟩ hf.continuousOn
  have hx1 : f x < 1 := hU hx
  have h2 : f (x * x) ≤ f x := hm (U.mul_mem hx hx)
  have hh : 2 * f x ≤ f (x * x) + f x * f x := by
    let A := (s x).val
    have e : (2 : ℕ) • (A - 1) = (s (x * x)).val - 1 - (A - 1) * (A - 1) := by
      rw [map_mul, Units.val_mul, two_smul]
      unfold A
      noncomm_ring
    calc
      _ = ‖(2 : ℕ) • (A - 1)‖ := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul]
        simp [f, A]
      _ ≤ _ := by
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)
  have hx0 : f x ≤ 0 := by nlinarith
  refine ⟨U.toSubgroup, U.toOpenSubgroup.isOpen, fun y hy => Units.ext ?_⟩
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hm (show y ∈ U from hy)).trans hx0))

private theorem closed_of_open_splitting {B P : Type} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (E : Subgroup (B × P)) (hE : IsClosed {b : B | (b, (1 : P)) ∈ E})
    (U : Subgroup P) (hU : IsOpen (U : Set P)) (hu : ∀ σ ∈ U, (1, σ) ∈ E) :
    IsClosed (E : Set (B × P)) := by
  apply E.isClosed_of_isLocallyClosedAt E.one_mem
  refine ⟨Prod.snd ⁻¹' (U : Set P), (hU.preimage continuous_snd).mem_nhds U.one_mem,
    _, hE.preimage continuous_fst, ?_⟩
  ext ⟨b, σ⟩
  refine and_congr_right fun hσ => ?_
  change (b, σ) ∈ E ↔ (b, (1 : P)) ∈ E
  have eq : (b, σ) = (b, (1 : P)) * (1, σ) := by simp
  rw [eq, E.mul_mem_cancel_right (hu σ hσ)]

end Closedness

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (M : DualModel F G L) (a : Choice F G)
local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F

private theorem semisimple (u : TorusDualPoints a) :
    Module.End.IsSemisimple (Matrix.toLin' (M.embed a u).val) := by
  obtain ⟨p, w, hw⟩ := (M.isDual a).2.2.1
  apply (BaseChange.isSemisimple_toLin'_conj_iff p⁻¹ _).mp
  rw [inv_inv]
  change BaseChange.IsSemisimpleMatrix (p * M.embed a u * p⁻¹).val
  rw [hw]
  exact BaseChange.isSemisimple_toLin'_diagonal _

private def expPoint (f : a.lattice K →ₗ[ℤ] ℂ) (t : ℂ) : TorusDualPoints a where
  toFun x := Units.mk0 (Complex.exp (t * f x.toAdd)) (Complex.exp_ne_zero _)
  map_one' := by apply Units.ext; simp
  map_mul' x y := by apply Units.ext; simp [mul_add, Complex.exp_add]

private theorem exists_log [NumberField F] (v : TorusDualPoints a) :
    ∃ f : a.lattice K →ₗ[ℤ] ℂ, expPoint a f 1 = v := by
  have : Module.Free ℤ (a.lattice K) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).free_finite_cocharacterLattice.1
  let b := Module.Free.chooseBasis ℤ (a.lattice K)
  let f := b.constr ℤ fun i => Complex.log (v (ofAdd (b i)))
  refine ⟨f, ?_⟩
  have h : addPoint a (expPoint a f 1) = addPoint a v := by
    apply b.ext
    intro i
    apply Additive.toMul.injective
    apply Units.ext
    change Complex.exp (1 * f (b i)) = (v (ofAdd (b i)) : ℂ)
    unfold f
    rw [Module.Basis.constr_basis, one_mul, Complex.exp_log (Units.ne_zero _)]
  exact congrArg (mulPoint a) h

private theorem continuous_exp (f : a.lattice K →ₗ[ℤ] ℂ) :
    Continuous fun t => M.embed a (expPoint a f t) := by
  obtain ⟨p, w, hw⟩ := (M.isDual a).2.2.1
  let r := fun t => p * M.embed a (expPoint a f t) * p⁻¹
  have hr : Continuous r := by
    rw [Units.continuous_iff]
    constructor
    · refine continuous_matrix fun i j => ?_
      change Continuous fun t => (p * M.embed a (expPoint a f t) * p⁻¹).val i j
      simp only [hw, Matrix.diagonal_apply]
      by_cases h : i = j
      · simp only [ite_eq_left h]
        exact Complex.continuous_exp.comp (continuous_id.mul continuous_const)
      · simp only [ite_eq_right h]; exact continuous_const
    · refine continuous_matrix fun i j => ?_
      have e (t : ℂ) : (r t)⁻¹ = p * M.embed a (expPoint a f t)⁻¹ * p⁻¹ := by
        rw [show M.embed a (expPoint a f t)⁻¹ = (M.embed a (expPoint a f t))⁻¹ from
          map_inv (M.embed a) _]
        unfold r
        group
      simp only [e, hw, Matrix.diagonal_apply]
      by_cases h : i = j
      · simp only [ite_eq_left h, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
        exact (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).inv₀
          fun t => Complex.exp_ne_zero _
      · simp only [ite_eq_right h]; exact continuous_const
  have h : Continuous fun t => p⁻¹ * r t * p := (continuous_const.mul hr).mul continuous_const
  simpa [r, mul_assoc] using h

private def central (s : ComplexGL L.n) : Subgroup (ComplexGL L.n) where
  carrier := {g | g ∈ L.dual ∧ s * g = g * s}
  one_mem' := ⟨L.dual.one_mem, by simp⟩
  mul_mem' hx hy := ⟨L.dual.mul_mem hx.1 hy.1, (Commute.mul_right hx.2 hy.2).eq⟩
  inv_mem' hx := ⟨L.dual.inv_mem hx.1, (Commute.inv_right hx.2).eq⟩

private def componentSubgroup {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (C : Subgroup B) : Subgroup B where
  carrier := connectedComponentIn (C : Set B) 1
  one_mem' := mem_connectedComponentIn C.one_mem
  mul_mem' {x y} hx hy := by
    have h := isPreconnected_connectedComponentIn (F := (C : Set B)) (x := 1)
    have h' : x ∈ C := connectedComponentIn_subset _ _ hx
    have hm : (fun z => x * z) '' connectedComponentIn (C : Set B) 1 ⊆
        connectedComponentIn (C : Set B) x := by
      refine (h.image _ (continuous_const.mul continuous_id).continuousOn).subset_connectedComponentIn
        ⟨1, mem_connectedComponentIn C.one_mem, mul_one x⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact C.mul_mem h' (connectedComponentIn_subset _ _ hz)
    rw [connectedComponentIn_eq hx]
    exact hm ⟨y, hy, rfl⟩
  inv_mem' {x} hx := by
    have hm : Inv.inv '' connectedComponentIn (C : Set B) 1 ⊆
        connectedComponentIn (C : Set B) 1 := by
      refine (isPreconnected_connectedComponentIn.image _
        continuous_inv.continuousOn).subset_connectedComponentIn
        ⟨1, mem_connectedComponentIn C.one_mem, inv_one⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact C.inv_mem (connectedComponentIn_subset _ _ hz)
    exact hm ⟨x, hx, rfl⟩

private abbrev kernel (u : TorusDualPoints a) :=
  componentSubgroup (central (L := L) (M.embed a u))

private theorem kernel_mem (u : TorusDualPoints a) {g : ComplexGL L.n} (h : g ∈ kernel M a u) :
    g ∈ L.dual ∧ M.embed a u * g = g * M.embed a u :=
  connectedComponentIn_subset {g | g ∈ L.dual ∧ M.embed a u * g = g * M.embed a u} 1 h

include M in
private theorem dual_closed : IsClosed (L.dual : Set (ComplexGL L.n)) :=
  M.closed.preimage (show Continuous (fun g : ComplexGL L.n => (g, (1 : Γ))) from
    continuous_id.prodMk continuous_const)

private theorem kernel_closed (u : TorusDualPoints a) :
    IsClosed (kernel M a u : Set (ComplexGL L.n)) := by
  let C := central (L := L) (M.embed a u)
  have hC : IsClosed (C : Set (ComplexGL L.n)) :=
    (dual_closed M).inter (isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
  change IsClosed (connectedComponentIn (C : Set (ComplexGL L.n)) 1)
  rw [connectedComponentIn_eq_image C.one_mem]
  exact hC.isClosedMap_subtype_val _ isClosed_connectedComponent

private theorem torus_le [NumberField F] (u : TorusDualPoints a) :
    (M.embed a).range ≤ kernel M a u := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨f, hf⟩ := exists_log a v
  have hz : expPoint a f 0 = 1 := by
    apply MonoidHom.ext
    intro x
    apply Units.ext
    simp [expPoint]
  have hc : Set.range (fun t => M.embed a (expPoint a f t)) ⊆
      {g | g ∈ L.dual ∧ M.embed a u * g = g * M.embed a u} := by
    rintro _ ⟨t, rfl⟩
    exact ⟨(M.isDual a).2.1 ⟨_, rfl⟩, by rw [← map_mul, ← map_mul, mul_comm u]⟩
  exact (isConnected_range (continuous_exp M a f)).isPreconnected.subset_connectedComponentIn
    (x := 1) ⟨0, by simp [hz]⟩ hc ⟨1, by simp [hf]⟩

private theorem act_identity (v : TorusDualPoints a) : act a 1 v = v := by
  apply MonoidHom.ext
  intro y
  change v (ofAdd (torusAction a (1 : Γ)⁻¹ y.toAdd)) = _
  rw [inv_one, map_one]
  rfl

private theorem act_product (σ τ : Γ) (v : TorusDualPoints a) :
    act a (σ * τ) v = act a σ (act a τ v) :=
  congrArg (mulPoint a) (torusAct_mul a σ τ (addPoint a v))

/-- The subgroup acting exactly by the given Galois action on the torus. -/
private def lifts : Subgroup (ComplexGL L.n × Γ) where
  carrier := {x | x ∈ L.group ∧
    ∀ z, x.1 * M.embed a z * x.1⁻¹ = M.embed a (act a x.2 z)}
  one_mem' := ⟨L.group.one_mem, fun z => by simp [act_identity]⟩
  mul_mem' {x y} hx hy := by
    refine ⟨L.group.mul_mem hx.1 hy.1, fun z => ?_⟩
    change x.1 * y.1 * M.embed a z * (x.1 * y.1)⁻¹ = M.embed a (act a (x.2 * y.2) z)
    rw [act_product, ← hx.2, ← hy.2]
    group
  inv_mem' {x} hx := by
    refine ⟨L.group.inv_mem hx.1, fun z => ?_⟩
    have e := hx.2 (act a x.2⁻¹ z)
    rw [← act_product, mul_inv_cancel, act_identity] at e
    change x.1⁻¹ * M.embed a z * (x.1⁻¹)⁻¹ = M.embed a (act a x.2⁻¹ z)
    rw [← e]
    group

private theorem lift_conj (u : TorusDualPoints a) {g : ComplexGL L.n} {σ : Γ}
    (hg : (g, σ) ∈ lifts M a) :
    M.embed a u * g * (M.embed a u)⁻¹ = cocycle M a u σ * g := by
  have e : g * M.embed a u * g⁻¹ = M.embed a (act a σ u) := hg.2 u
  unfold cocycle
  rw [map_mul, show M.embed a (act a σ u)⁻¹ = (M.embed a (act a σ u))⁻¹ from
    map_inv (M.embed a) _, ← e]
  group

private theorem normalize (u : TorusDualPoints a) (hc : IsCocycle L (cocycle M a u))
    {g : ComplexGL L.n} {σ : Γ} (hg : (g, σ) ∈ lifts M a)
    {h : ComplexGL L.n} (hh : h ∈ kernel M a u) : g * h * g⁻¹ ∈ kernel M a u := by
  let C := central (L := L) (M.embed a u)
  have norm (x : ComplexGL L.n) (hx : x ∈ C) : g * x * g⁻¹ ∈ C := by
    have hd : g * x * g⁻¹ ∈ L.dual := by
      change (g * x * g⁻¹, (1 : Γ)) ∈ L.group
      simpa using L.group.mul_mem (L.group.mul_mem hg.1
        (show (x, (1 : Γ)) ∈ L.group from hx.1)) (L.group.inv_mem hg.1)
    refine ⟨hd, ?_⟩
    have he := lift_conj M a u hg
    have hcen := Subgroup.mem_centralizer_iff.mp (hc.2.1 σ).2 _ hd
    have hs : M.embed a u * (g * x * g⁻¹) * (M.embed a u)⁻¹ = g * x * g⁻¹ := by
      calc
        _ = (M.embed a u * g * (M.embed a u)⁻¹) *
          (M.embed a u * x * (M.embed a u)⁻¹) * (M.embed a u * g * (M.embed a u)⁻¹)⁻¹ := by group
        _ = cocycle M a u σ * (g * x * g⁻¹) * (cocycle M a u σ)⁻¹ := by
          rw [he, hx.2, mul_inv_cancel_right]
          group
        _ = _ := by rw [← hcen, mul_inv_cancel_right]
    exact mul_inv_eq_iff_eq_mul.mp hs
  have hm : (fun x => g * x * g⁻¹) '' connectedComponentIn (C : Set (ComplexGL L.n)) 1 ⊆
      connectedComponentIn (C : Set (ComplexGL L.n)) 1 := by
    refine (isPreconnected_connectedComponentIn.image _
      ((continuous_const.mul continuous_id).mul continuous_const).continuousOn).subset_connectedComponentIn
      ⟨1, mem_connectedComponentIn C.one_mem, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact norm x (connectedComponentIn_subset _ _ hx)
  exact hm ⟨h, hh, rfl⟩

/-- Products of a connected centralizer element and a torus lift. -/
private def extension (u : TorusDualPoints a) (hc : IsCocycle L (cocycle M a u)) :
    Subgroup (ComplexGL L.n × Γ) where
  carrier := {x | ∃ h ∈ kernel M a u, ∃ g, (g, x.2) ∈ lifts M a ∧ x.1 = h * g}
  one_mem' := ⟨1, (kernel M a u).one_mem, 1, (lifts M a).one_mem, (one_mul _).symm⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨h, hh, g, hg, hx⟩ := hx
    obtain ⟨k, hk, f, hf, hy⟩ := hy
    refine ⟨_, (kernel M a u).mul_mem hh (normalize M a u hc hg hk), g * f,
      (lifts M a).mul_mem hg hf, ?_⟩
    rw [Prod.fst_mul, hx, hy]
    group
  inv_mem' {x} hx := by
    obtain ⟨h, hh, g, hg, hx⟩ := hx
    have hi : (g⁻¹, x.2⁻¹) ∈ lifts M a := (lifts M a).inv_mem hg
    refine ⟨_, normalize M a u hc hi ((kernel M a u).inv_mem hh), g⁻¹, hi, ?_⟩
    change x.1⁻¹ = _
    rw [hx]
    group

private theorem lift_mem (u : TorusDualPoints a) (hc : IsCocycle L (cocycle M a u))
    {g : ComplexGL L.n} {σ : Γ} (hg : (g, σ) ∈ lifts M a) :
    (g, σ) ∈ extension M a u hc :=
  ⟨1, (kernel M a u).one_mem, g, hg, (one_mul _).symm⟩

private theorem extension_kernel [NumberField F] (u : TorusDualPoints a)
    (hc : IsCocycle L (cocycle M a u)) :
    (extension M a u hc).comap (MonoidHom.inl (ComplexGL L.n) Γ) = kernel M a u := by
  ext x
  change (x, (1 : Γ)) ∈ extension M a u hc ↔ x ∈ kernel M a u
  constructor
  · rintro ⟨h, hh, g, hg, hx⟩
    have hm : g ∈ L.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set (ComplexGL L.n)) := by
      refine ⟨hg.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro _ ⟨v, rfl⟩
      have he : g * M.embed a v * g⁻¹ = M.embed a (act a 1 v) := hg.2 v
      rw [act_identity] at he
      exact (mul_inv_eq_iff_eq_mul.mp he).symm
    rw [(M.isDual a).2.2.2.1] at hm
    change x = h * g at hx
    rw [hx]
    exact (kernel M a u).mul_mem hh (torus_le M a u hm)
  · exact fun hx => ⟨x, hx, 1, (lifts M a).one_mem, (mul_one _).symm⟩

private theorem open_lifts [NumberField F] :
    ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ σ ∈ U, (1, σ) ∈ lifts M a := by
  obtain ⟨s, hs, hmem⟩ := M.section_exists
  obtain ⟨V, hV, hv⟩ := open_trivial s hs
  refine ⟨V ⊓ (torusAction a).ker, hV.inter (torusAction_open a), fun σ hσ => ⟨?_, ?_⟩⟩
  · rw [← hv σ hσ.1]
    exact hmem σ
  · intro v
    have he : act a σ v = v := by
      apply MonoidHom.ext
      intro y
      change v (ofAdd (torusAction a σ⁻¹ y.toAdd)) = _
      rw [show torusAction a σ⁻¹ = 1 from (torusAction a).ker.inv_mem hσ.2]
      rfl
    simp [he]

private theorem extension_conj (u : TorusDualPoints a) (hc : IsCocycle L (cocycle M a u))
    (x : ComplexGL L.n × Γ) (hx : x ∈ extension M a u hc) :
    (M.embed a u, (1 : Γ)) * x * (M.embed a u, (1 : Γ))⁻¹ = (cocycle M a u x.2, (1 : Γ)) * x := by
  obtain ⟨h, hh, g, hg, he⟩ := hx
  obtain ⟨hd, hs⟩ := kernel_mem M a u hh
  have hz := Subgroup.mem_centralizer_iff.mp (hc.2.1 x.2).2 h hd
  apply Prod.ext
  · change M.embed a u * x.1 * (M.embed a u)⁻¹ = cocycle M a u x.2 * x.1
    rw [he, ← mul_assoc, hs, mul_assoc h, mul_assoc h, lift_conj M a u hg, ← mul_assoc, hz,
      mul_assoc]
  · simp

/-- A preconnected set through the identity covered by finitely many cosets of
a closed subgroup stays in that subgroup. -/
private theorem subset_of_finite_cosets {B I : Type} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [Finite I] (Z : Subgroup B) (hZ : IsClosed (Z : Set B))
    (s : Set B) (hs : IsPreconnected s) (h1 : (1 : B) ∈ s)
    (f : I → B) (hf : ∀ x ∈ s, ∃ i, x * (f i)⁻¹ ∈ Z) : s ⊆ (Z : Set B) := by
  let V := ⋃ i : {i // f i ∉ Z}, {x : B | x * (f i.val)⁻¹ ∈ Z}
  have hV : IsClosed V := isClosed_iUnion_of_finite fun i =>
    hZ.preimage (continuous_id.mul continuous_const)
  have hcover : s ⊆ (Z : Set B) ∪ V := by
    intro x hx
    obtain ⟨i, hi⟩ := hf x hx
    by_cases h : f i ∈ Z
    · exact Or.inl (by simpa using Z.mul_mem hi h)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, h⟩, hi⟩)
  intro x hx
  by_contra h
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.mp hs _ _ hZ hV hcover
    ⟨1, h1, Z.one_mem⟩ ⟨x, hx, (hcover hx).resolve_left h⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy'
  have hinv : (f i.val)⁻¹ ∈ Z := (Z.mul_mem_cancel_left hy).mp hi
  exact i.property (Z.inv_mem_iff.mp hinv)

private theorem elliptic [NumberField F] (ha : IsEllipticTorus a)
    (hz : ∀ v : TorusDualPoints a, toScDual a v = 1 → M.embed a v ∈ Endoscopy.Data.center L)
    (u : TorusDualPoints a) (hc : IsCocycle L (cocycle M a u)) :
    connectedComponentIn {h | h ∈ kernel M a u ∧ ∀ x ∈ extension M a u hc,
      MonoidHom.inl (ComplexGL L.n) Γ h * x = x * MonoidHom.inl (ComplexGL L.n) Γ h} 1 ⊆
      (Endoscopy.Data.center L : Set (ComplexGL L.n)) := by
  have : Finite (fixedDual (scAction a)) := (kottwitzGroup_exact a ha).1
  choose v hv using fun i : fixedDual (scAction a) => exists_lift a i.val
  have hZ : IsClosed (Endoscopy.Data.center L : Set (ComplexGL L.n)) :=
    (dual_closed M).inter (Set.isClosed_centralizer _)
  refine subset_of_finite_cosets _ hZ _ isPreconnected_connectedComponentIn
    (mem_connectedComponentIn ⟨(kernel M a u).one_mem, fun x _ => by
      rw [map_one, one_mul, mul_one]⟩)
    (fun i => M.embed a (v i)) ?_
  intro z hz'
  obtain ⟨hk, hcomm⟩ := connectedComponentIn_subset _ _ hz'
  have hcomm' (g : ComplexGL L.n) (σ : Γ) (hg : (g, σ) ∈ extension M a u hc) :
      z * g = g * z := congrArg Prod.fst (hcomm _ hg)
  have hm : z ∈ L.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set (ComplexGL L.n)) := by
    refine ⟨(kernel_mem M a u hk).1, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro g hg
    apply (hcomm' g 1 _).symm
    change g ∈ (extension M a u hc).comap (MonoidHom.inl (ComplexGL L.n) Γ)
    rw [extension_kernel]
    exact torus_le M a u hg
  rw [(M.isDual a).2.2.2.1] at hm
  obtain ⟨w, hw⟩ := hm
  have hwf : w ∈ fixedDual (torusAction a) := by
    intro σ y
    obtain ⟨g, hg, hg'⟩ := (M.isDual a).2.2.2.2.2 σ⁻¹
    have h := hcomm' g σ⁻¹ (lift_mem M a u hc ⟨hg, hg'⟩)
    have he := hg' w
    rw [inv_inv, hw, ← h, mul_inv_cancel_right, ← hw] at he
    exact DFunLike.congr_fun ((M.isDual a).1 he.symm) (ofAdd y)
  let i := fixedToSc a ⟨w, hwf⟩
  refine ⟨i, ?_⟩
  have ht : toScDual a (w * (v i)⁻¹) = 1 := by
    rw [map_mul, show toScDual a (v i)⁻¹ = (toScDual a (v i))⁻¹ from map_inv (toScDual a) _, hv]
    exact mul_inv_cancel (toScDual a w)
  have h := hz _ ht
  rw [map_mul, show M.embed a (v i)⁻¹ = (M.embed a (v i))⁻¹ from map_inv (M.embed a) _, hw] at h
  exact h

end PairLift

open PairLift

/-- The subgroup generated by the connected centralizer and the individual
Galois lifts has the required kernel, conjugation action and ellipticity. -/
theorem pairExtension : PairExtensionStatement := by
  intro F _ _ G L M a ha hz u hc
  obtain ⟨U, hU, hu⟩ := open_lifts M a
  have hU' (σ) (hσ : σ ∈ U) := lift_mem M a u hc (hu σ hσ)
  have hclosed : IsClosed {g | (g, (1 : Gal(AlgebraicClosure F/F))) ∈ extension M a u hc} := by
    change IsClosed ((extension M a u hc).comap
      (MonoidHom.inl (ComplexGL L.n) Gal(AlgebraicClosure F/F)) : Set (ComplexGL L.n))
    rw [extension_kernel]
    exact kernel_closed M a u
  refine ⟨extension M a u hc, ?_⟩
  unfold IsExtension
  dsimp only
  rw [extension_kernel]
  refine ⟨?_, closed_of_open_splitting _ hclosed U hU hU', semisimple M a u, rfl,
    torus_le M a u, ?_, ⟨U, hU, hU'⟩, extension_conj M a u hc, elliptic M a ha hz u hc⟩
  · rintro ⟨x, σ⟩ ⟨h, hh, g, hg, he⟩
    change x = h * g at he
    rw [he]
    simpa using L.group.mul_mem (show (h, (1 : Gal(AlgebraicClosure F/F))) ∈ L.group from
      (kernel_mem M a u hh).1) (show (g, σ) ∈ L.group from hg.1)
  · intro σ
    obtain ⟨g, hg, hg'⟩ := (M.isDual a).2.2.2.2.2 σ
    exact ⟨g, lift_mem M a u hc ⟨hg, hg'⟩, hg'⟩

end Langlands.Stabilization.Elliptic
