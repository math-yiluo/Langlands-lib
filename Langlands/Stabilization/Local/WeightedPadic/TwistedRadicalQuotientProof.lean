import Langlands.Stabilization.Local.WeightedPadic.TwistedRadicalQuotient
import Langlands.Analysis.Local.QuotientAutomorphismProof
import Langlands.GroupScheme.Lie.Intersection
import Langlands.GroupScheme.UnipotentClosedSubgroupProof

/-! # The half-modulus ratio for inverse twisted conjugation on a radical quotient -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RadicalBalance
section Determinants

variable {F P V Q : Type} [Field F]
  [AddCommGroup P] [Module F P] [AddCommGroup V] [Module F V]
  [AddCommGroup Q] [Module F Q] [FiniteDimensional F V]

-- The exact sequence calculation of SimultaneousTransfer.LeviDiscriminant.
private theorem det_exact (A : Module.End F P) (B : Module.End F V) (C : Module.End F Q)
    (i : P →ₗ[F] V) (q : V →ₗ[F] Q) (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    (hA : ∀ x, B (i x) = i (A x)) (hC : ∀ x, q (B x) = C (q x)) :
    LinearMap.det B = LinearMap.det A * LinearMap.det C := by
  have hW : q.ker ≤ q.ker.comap B := by
    intro x hx
    change q (B x) = 0
    rw [hC, LinearMap.mem_ker.mp hx, map_zero]
  rw [LinearMap.det_eq_det_mul_det q.ker B hW]
  congr 1
  · let e : P ≃ₗ[F] q.ker := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex)
    rw [← LinearMap.det_conj A e]
    congr 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (hA y)
  · let e := q.quotKerEquivOfSurjective hq
    rw [← LinearMap.det_conj _ e]
    congr 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := hq x
    change e (q.ker.mapQ q.ker B hW (e.symm (q y))) = C (q y)
    rw [show e.symm (q y) = q.ker.mkQ y from q.quotKerEquivOfSurjective_symm_apply hq y]
    exact hC y

private theorem det_dual (A : Module.End F V) : A.dualMap.det = A.det :=
  LinearMap.det_dualMap A

/-- For an invariant pairing, the determinants on the two spaces multiply to
those on the kernels. Here the same operator acts on both kernels. -/
private theorem paired_det [FiniteDimensional F Q]
    (b : V →ₗ[F] Q →ₗ[F] F) (i : P →ₗ[F] V) (j : P →ₗ[F] Q)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : i.range = b.ker) (hR : j.range = b.flip.ker)
    (C : Module.End F P) (A A' : Module.End F V) (D D' : Module.End F Q)
    (hA : ∀ x, A (A' x) = x) (hD : ∀ y, D (D' y) = y)
    (hiC : ∀ x, A (i x) = i (C x)) (hjC : ∀ x, D (j x) = j (C x))
    (hb : ∀ x y, b (A x) (D y) = b x y) :
    A.det * D.det = C.det ^ 2 := by
  let W := b.range
  let r : Q →ₗ[F] W →ₗ[F] F := W.subtype.flip
  have hr : Function.Surjective r := by
    change Function.Surjective (W.subtype : W →ₗ[F] Q →ₗ[F] F).flip
    exact (LinearMap.flip_surjective_iff₁ (K := F) (V₁ := ↥W) (V₂ := Q)
      (B := W.subtype)).mpr W.injective_subtype
  have hk : j.range = r.ker := by
    rw [hR]
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hy
      refine LinearMap.ext fun ⟨_, x, hx⟩ => ?_
      subst_vars
      exact LinearMap.congr_fun hy x
    · intro hy
      exact LinearMap.ext fun x => LinearMap.congr_fun hy (b.rangeRestrict x)
  have hT : ∀ x, D'.dualMap (b x) = b (A x) := by
    intro x
    refine LinearMap.ext fun y => ?_
    change b x (D' y) = b (A x) y
    rw [← hb x (D' y), hD]
  have hS : ∀ x, D.dualMap (b x) = b (A' x) := by
    intro x
    refine LinearMap.ext fun y => ?_
    change b x (D y) = b (A' x) y
    rw [← hb (A' x) y, hA]
  let T : Module.End F W := D'.dualMap.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (hT x).symm⟩)
  let S : Module.End F W := D.dualMap.restrict (by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (hS x).symm⟩)
  have hTS : T ∘ₗ S = LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext (LinearMap.ext fun y => ?_)
    change x.val (D (D' y)) = x.val y
    rw [hD]
  have hdet : LinearMap.det (A := F) (M := ↥W) T * LinearMap.det (A := F) (M := ↥W) S = 1 := by
    rw [← LinearMap.det_comp, hTS, LinearMap.det_id]
  rw [det_exact (Q := ↥W) C A T i b.rangeRestrict hi
      (LinearMap.range_eq_top.mp b.range_rangeRestrict)
      (hL.trans (LinearMap.ker_rangeRestrict b).symm) hiC (fun x => Subtype.ext (hT x).symm),
    det_exact (Q := ↥W →ₗ[F] F) C D S.dualMap j r hj hr hk hjC (fun _ => rfl),
    det_dual (F := F) (V := ↥W) S,
    mul_mul_mul_comm, hdet, mul_one, sq]

end Determinants

section Gradings

variable {F V : Type} [Field F] [CharZero F] [LieRing V] [LieAlgebra F V]
  [FiniteDimensional F V] [LieAlgebra.HasCentralRadical F V]

/-- The structural information about the zero and positive parts needed for the
pairing of two radicals. -/
private structure PositivePart (M U : Submodule F V) : Prop where
  orth : ∀ x, (∀ y ∈ U, killingForm F V x y = 0) ↔ x ∈ M ⊔ U
  stable : ∀ z ∈ M, ∀ x ∈ U, ⁅z, x⁆ ∈ U
  grading : ∃ H ∈ M, (∀ x ∈ M, ⁅H, x⁆ = 0) ∧ Disjoint M U ∧
    ∀ x, ⁅H, x⁆ = 0 → x ∈ M

/-- Compute the annihilator by separating the negative part with the Killing form. -/
private theorem of_grading (H : V) (E : ℤ → Submodule F V)
    (hE : ∀ n x, x ∈ E n ↔ ⁅H, x⁆ = (n : F) • x) (htop : ⨆ n, E n = ⊤) :
    PositivePart (E 0) (⨆ n : ℕ, E ((n : ℤ) + 1)) := by
  let U := ⨆ n : ℕ, E ((n : ℤ) + 1)
  let N := ⨆ n : ℕ, E (-((n : ℤ) + 1))
  let P := E 0 ⊔ U
  have hM (x : V) : x ∈ E 0 ↔ ⁅H, x⁆ = 0 := by simp only [hE, Int.cast_zero, zero_smul]
  refine ⟨?_, ?_, H, (hM H).mpr (lie_self _), fun x => (hM x).mp, ?_, fun x => (hM x).mpr⟩
  · have horth (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ U) : killingForm F V x y = 0 := by
      have hn (n : ℤ) (h : 0 ≤ n) (z : V) (hz : z ∈ E n) : killingForm F V z y = 0 := by
        refine Submodule.iSup_induction _ (motive := fun t => killingForm F V z t = 0)
          hy ?_ (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
        intro a t ht
        have he := LieModule.traceForm_apply_lie_apply' F V V H z t
        rw [(hE _ z).mp hz, (hE _ t).mp ht, map_smul, LinearMap.smul_apply, map_smul,
          smul_eq_mul, smul_eq_mul] at he
        have he' : ((n + ((a : ℤ) + 1) : ℤ) : F) * LieModule.traceForm F V V z t = 0 := by
          rw [Int.cast_add, add_mul, he, neg_add_cancel]
        exact (mul_eq_zero.mp he').resolve_left (Int.cast_ne_zero.mpr (by omega))
      obtain ⟨m, hm, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, LinearMap.add_apply, hn 0 le_rfl m hm, zero_add]
      exact Submodule.iSup_induction _ (motive := fun z => killingForm F V z y = 0) hu
        (fun n => hn _ (by omega)) (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
    have hsum : P ⊔ N = ⊤ := by
      apply top_unique
      rw [← htop]
      apply iSup_le
      intro n
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · apply le_sup_of_le_right
        exact le_iSup_of_le (-n - 1).toNat (by rw [show -(((-n - 1).toNat : ℤ) + 1) = n by omega])
      · exact le_sup_of_le_left le_sup_left
      · apply le_sup_of_le_left
        apply le_sup_of_le_right
        exact le_iSup_of_le (n - 1).toNat (by rw [show ((n - 1).toNat : ℤ) + 1 = n by omega])
    intro x
    refine ⟨fun hx => ?_, horth x⟩
    obtain ⟨p, hp, z, hz, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ P ⊔ N by rw [hsum]; exact Submodule.mem_top)
    have hz0 : z = 0 := by
      refine Weighted.LeviKillingPairing.eq_zero_of_killing_orthogonal (-H) (fun n => E (-n))
        (fun n x => by rw [hE, neg_lie, neg_eq_iff_eq_neg, Int.cast_neg, neg_smul]) ?_ hz ?_
      · exact (Equiv.neg ℤ).iSup_comp.trans htop
      · intro y hy
        simp only [neg_neg] at hy
        simpa only [map_add, LinearMap.add_apply, horth p hp y hy, zero_add] using hx y hy
    rwa [hz0, add_zero]
  · intro z hz x hx
    refine Submodule.iSup_induction _ (motive := fun t => ⁅z, t⁆ ∈ U)
      hx ?_ (by simp) (fun _ _ h₁ h₂ => by rw [lie_add]; exact U.add_mem h₁ h₂)
    intro n t ht
    apply Submodule.mem_iSup_of_mem n
    rw [hE, leibniz_lie, (hM z).mp hz, zero_lie, zero_add, (hE _ t).mp ht, lie_smul]
  · have hind : iSupIndep E := by
      have heig : E = fun n : ℤ => (LieAlgebra.ad F V H).eigenspace (n : F) := by
        funext n
        ext x
        rw [hE, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply]
      rw [heig]
      exact (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad F V H)).comp Int.cast_injective
    apply Disjoint.mono_right _ (hind.disjoint_biSup (x := 0) (y := {n : ℤ | 0 < n}) (by simp))
    exact iSup_le fun n => le_iSup₂_of_le ((n : ℤ) + 1) (by simp) le_rfl

omit [CharZero F] [LieAlgebra.HasCentralRadical F V] in
/-- The grading operator for `U` is invertible on `U ∩ (M + W)` and maps it into `W`. -/
private theorem paired_kernel {M U W : Submodule F V}
    (hU : PositivePart M U) (hW : PositivePart M W) (x : V) (hx : x ∈ U) :
    (∀ y ∈ W, killingForm F V x y = 0) ↔ x ∈ W := by
  rw [hW.orth]
  refine ⟨fun h => ?_, fun h => (show W ≤ M ⊔ W from le_sup_right) h⟩
  obtain ⟨H, hm, hz, hd, hker⟩ := hU.grading
  let S := U ⊓ (M ⊔ W)
  have hmem (y : V) (hy : y ∈ S) : ⁅H, y⁆ ∈ W := by
    obtain ⟨m, h₁, w, h₂, rfl⟩ := Submodule.mem_sup.mp hy.2
    rw [lie_add, hz m h₁, zero_add]
    exact hW.stable H hm w h₂
  let T : Module.End F S := (LieAlgebra.ad F V H).restrict (fun y hy =>
    ⟨hU.stable H hm y hy.1, (show W ≤ M ⊔ W from le_sup_right) (hmem y hy)⟩)
  have ht : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => Subtype.ext (Submodule.disjoint_def.mp hd _
      (hker y.val (congrArg Subtype.val hy)) y.property.1)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp ht ⟨x, hx, h⟩
  rw [← show ⁅H, y.val⁆ = x from congrArg Subtype.val hy]
  exact hmem _ y.property

end Gradings

section Geometry
open CategoryTheory.Limits
open scoped Lie.FieldLie

variable {F : Type} [Field F] {G U V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]

-- Differential identities as in SimultaneousTransfer.LeviDiscriminant.
private theorem differential_inv (a : G ≅ G) (x : Additive (lieKernel G F)) :
    Lie.targetMapLinear a.hom F (Lie.targetMapLinear a.inv F x) = x := by
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, Iso.inv_hom_id,
    ← Lie.targetMapLieHom_toLinearMap, Lie.targetMapLieHom_id]
  rfl

open scoped Lie.FieldLie in
private theorem differential_killing (a : G ≅ G) (x y : Additive (lieKernel G F)) :
    killingForm F (Additive (lieKernel G F))
      (Lie.targetMapLinear a.hom F x) (Lie.targetMapLinear a.hom F y) =
    killingForm F (Additive (lieKernel G F)) x y := by
  have h : Function.Bijective (Lie.targetMapLieHom a.hom F) :=
    ⟨Function.LeftInverse.injective (g := Lie.targetMapLinear a.inv F)
      (differential_inv a.symm), fun z => ⟨_, differential_inv a z⟩⟩
  exact LieAlgebra.killingForm_of_equiv_apply (LieEquiv.ofBijective _ h) x y

private theorem differential_square (a : G ≅ G) (b : U ≅ U) (j : U ⟶ G)
    (hsq : b.hom ≫ j = j ≫ a.hom) (x : Additive (lieKernel U F)) :
    Lie.targetMapLinear a.hom F (Lie.targetMapLinear j F x) =
      Lie.targetMapLinear j F (Lie.targetMapLinear b.hom F x) := by
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← hsq,
    Lie.targetMapLinear_comp, LinearMap.comp_apply]

variable (i : U ⟶ G) (j : V ⟶ G)

omit [IsAffineHom G.X.hom] [IsAffineHom U.X.hom] [IsAffineHom V.X.hom] in
/-- Restrict the automorphisms to the scheme-theoretic intersection. -/
private theorem intersection_action (a : U ≅ U) (b : V ≅ V) (g : G ≅ G)
    (ha : a.hom ≫ i = i ≫ g.hom) (hb : b.hom ≫ j = j ≫ g.hom) :
    ∃ c : subgroupIntersection i j ≅ subgroupIntersection i j,
      c.hom ≫ subgroupIntersectionFst i j = subgroupIntersectionFst i j ≫ a.hom ∧
      c.hom ≫ subgroupIntersectionSnd i j = subgroupIntersectionSnd i j ≫ b.hom ∧
      c.hom ≫ subgroupIntersectionHom i j = subgroupIntersectionHom i j ≫ g.hom := by
  have hi := pullback.map_isIso i j i j a.hom b.hom g.hom ha.symm hb.symm
  refine ⟨@asIso _ _ _ _ _ hi, ?_, ?_, ?_⟩
  · simp [asIso, subgroupIntersection, subgroupIntersectionFst, pullback.map]
  · simp [asIso, subgroupIntersection, subgroupIntersectionSnd, pullback.map]
  · simp [asIso, subgroupIntersection, subgroupIntersectionHom, subgroupIntersectionFst,
      pullback.map, ha, Category.assoc]

variable [IsAffineHom (subgroupIntersection i j).X.hom]

private theorem tangent_projections :
    let f := Lie.targetMapLinear (subgroupIntersectionFst i j) F
    let s := Lie.targetMapLinear (subgroupIntersectionSnd i j) F
    let I := Lie.targetMapLinear i F
    let J := Lie.targetMapLinear j F
    (∀ x, x ∈ f.range ↔ I x ∈ J.range) ∧ (∀ y, y ∈ s.range ↔ J y ∈ I.range) := by
  intro f s I J
  have h (z) : I (f z) = J (s z) := by
    dsimp only [I, J, f, s]
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, subgroupIntersection_condition,
      Lie.targetMapLinear_comp, LinearMap.comp_apply]
  constructor
  · intro x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨s z, (h z).symm⟩
    · rintro ⟨y, hy⟩
      refine ⟨Additive.ofMul (Lie.kernelIntersectionLift i j F x.toMul y.toMul
        (congrArg (fun w => w.toMul.val) hy.symm)), ?_⟩
      exact congrArg Additive.ofMul (Lie.kernelIntersectionLift_fst i j F _ _ _)
  · intro y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨f z, h z⟩
    · rintro ⟨x, hx⟩
      refine ⟨Additive.ofMul (Lie.kernelIntersectionLift i j F x.toMul y.toMul
        (congrArg (fun w => w.toMul.val) hx)), ?_⟩
      exact congrArg Additive.ofMul (Lie.kernelIntersectionLift_snd i j F _ _ _)

set_option maxHeartbeats 800000 in
private theorem intersection_det [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType U.X.hom] [LocallyOfFiniteType V.X.hom]
    (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (M : Submodule F (Additive (lieKernel G F)))
    (hu : PositivePart M (Lie.targetMapLinear i F).range)
    (hv : PositivePart M (Lie.targetMapLinear j F).range)
    (a : U ≅ U) (b : V ≅ V) (g : G ≅ G)
    (ha : a.hom ≫ i = i ≫ g.hom) (hb : b.hom ≫ j = j ≫ g.hom)
    (c : subgroupIntersection i j ≅ subgroupIntersection i j)
    (h₁ : c.hom ≫ subgroupIntersectionFst i j = subgroupIntersectionFst i j ≫ a.hom)
    (h₂ : c.hom ≫ subgroupIntersectionSnd i j = subgroupIntersectionSnd i j ≫ b.hom) :
    (Lie.targetMapLinear a.hom F).det * (Lie.targetMapLinear b.hom F).det =
      (Lie.targetMapLinear c.hom F).det ^ 2 := by
  let I := Lie.targetMapLinear i F
  let J := Lie.targetMapLinear j F
  let K := killingForm F (Additive (lieKernel G F))
  let B := (K ∘ₗ I).compl₂ J
  have hf := isClosedSubgroup_subgroupIntersectionFst i hj
  have hs : IsClosedSubgroup (subgroupIntersectionSnd i j) := by
    change IsClosedImmersion (subgroupIntersectionSnd i j).hom.hom.left
    exact MorphismProperty.of_isPullback (subgroupIntersection_isPullback_scheme i j) hi
  let : Mono (subgroupIntersectionFst i j).hom.hom := hf.mono_overHom
  let : Mono (subgroupIntersectionSnd i j).hom.hom := hs.mono_overHom
  obtain ⟨hf', hs'⟩ := tangent_projections i j
  refine paired_det B _ _ (Lie.targetMapLinear_injective (subgroupIntersectionFst i j) F)
    (Lie.targetMapLinear_injective (subgroupIntersectionSnd i j) F) ?_ ?_ _ _ _ _ _
    (differential_inv a) (differential_inv b) (differential_square _ _ _ h₁)
    (differential_square _ _ _ h₂) ?_
  · ext x
    rw [hf', ← paired_kernel hu hv _ (LinearMap.mem_range_self _ _), LinearMap.mem_ker]
    constructor
    · exact fun h => LinearMap.ext fun y => h _ (LinearMap.mem_range_self _ y)
    · rintro h _ ⟨y, rfl⟩
      exact LinearMap.congr_fun h y
  · ext y
    rw [hs', ← paired_kernel hv hu _ (LinearMap.mem_range_self _ _), LinearMap.mem_ker]
    constructor
    · intro h
      refine LinearMap.ext fun x => ?_
      change killingForm F _ (I x) (J y) = 0
      rw [LieModule.traceForm_comm]
      exact h _ (LinearMap.mem_range_self _ x)
    · rintro h _ ⟨x, rfl⟩
      rw [LieModule.traceForm_comm]
      exact LinearMap.congr_fun h x
  · intro x y
    change K (I (Lie.targetMapLinear a.hom F x)) (J (Lie.targetMapLinear b.hom F y)) = K (I x) (J y)
    rw [← differential_square _ _ _ ha, ← differential_square _ _ _ hb]
    exact differential_killing g _ _

end Geometry

section Haar
open HarmonicAnalysis

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
  (ν : Measure H) [ν.IsHaarMeasure] [ν.Regular]

private theorem haar_eq (φ : H ≃ₜ* H) {r : ℝ≥0} (h : ν.map φ = (r : ℝ≥0∞)⁻¹ • ν) :
    mulEquivHaarChar φ = r := by
  apply ParabolicChart.scale_unique ν
  rw [← h]
  have hn : (mulEquivHaarChar φ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (mulEquivHaarChar_pos φ).ne'
  conv_lhs => rw [← mulEquivHaarChar_smul_map ν φ]
  rw [ENNReal.smul_def (mulEquivHaarChar φ), smul_smul,
    ENNReal.inv_mul_cancel hn ENNReal.coe_ne_top, one_smul]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {U : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom U.X.hom]
  [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]

include ν in
set_option maxHeartbeats 800000 in
/-- Compute a Haar character in any realization of the unipotent group on points. -/
private theorem unipotent_haar (hu : IsUnipotent U) (c : U ≅ U)
    (e : rationalPoints U ≃ₜ* H) (φ : H ≃ₜ* H)
    (he : ∀ x, φ (e x) = e (rationalPoints.map c.hom x)) :
    mulEquivHaarChar φ = (LocalField.residueNormalizedAbsoluteValue F
      (Lie.targetMapLinear c.hom F).det).toNNReal := by
  obtain ⟨d, l, E, -, -, ha, hW⟩ := Unipotent.exists_expCoordinates hu
  obtain ⟨N, W, h₀, hN, hanti, hs, hm⟩ := hW c
  have : LocallyCompactSpace (Fin d → F) := locallyCompactSpace_of_finiteDimensional F _
  have : SecondCountableTopology (Fin d → F) := secondCountableTopology_of_finiteDimensional F _
  let A := l.toLinearMap ∘ₗ Lie.targetMapLinear c.hom F ∘ₗ l.symm.toLinearMap
  let D := E.trans e.toHomeomorph
  have hφ (x) : φ (D x) = D (A x) := (he (E x)).trans (congrArg e (ha _ x))
  have hi : Function.Injective A := fun x y h => D.injective (φ.injective
    ((hφ x).trans ((congrArg D h).trans (hφ y).symm)))
  have hA (n) (w) (hw : w ∈ W n) : A w ∈ W n := by
    exact (show (W n).map A ≤ W n from (hs n).le) ⟨w, hw, rfl⟩
  have hdet : A.det = (Lie.targetMapLinear c.hom F).det := LinearMap.det_conj _ l
  rw [← hdet]
  apply haar_eq ν
  refine (ParabolicChart.map_of_filtered ν W N h₀ hN hanti D ?_ A hA hi φ φ.continuous ?_).2
  · intro k a b s t h₁ h₂
    change E.symm (e.symm (e (E (a + s)) * e (E (b + t)))) -
      E.symm (e.symm (e (E a) * e (E b))) - (s + t) ∈ W (k + 1)
    simp only [← map_mul e, ContinuousMulEquiv.symm_apply_apply]
    exact hm k a b s t h₁ h₂
  · intro k x w hw
    simp [hφ]

end Haar

section Charts
open Langlands.AlgebraicGeometry.PointTopology
open scoped Lie.FieldLie

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (P Q : SourceLevi X M)

local notation "i₁" => P.L.radical ≫ P.L.incl
local notation "i₂" => Q.L.radical ≫ Q.L.incl
local notation "C₀" => subgroupIntersection i₁ i₂
local notation "k₀" => subgroupIntersectionHom i₁ i₂
local notation "H₀" => P.L.chart.U.subgroupOf Q.L.chart.U

private theorem radical_closed : IsClosedSubgroup (P.L.radical ≫ P.L.incl) :=
  P.L.unipotent.1.isClosedSubgroup.comp P.L.parabolic.isClosedSubgroup

private theorem intersection_closed : IsClosedSubgroup k₀ :=
  isClosedSubgroup_subgroupIntersectionHom (radical_closed P) (radical_closed Q)

private theorem intersection_affine : IsAffineHom (C₀).X.hom := (intersection_closed P Q).isAffineHom
private theorem intersection_finite : LocallyOfFiniteType (C₀).X.hom :=
  (intersection_closed P Q).locallyOfFiniteType
private theorem intersection_aff : IsAffine (C₀).X.left := by
  have := intersection_affine P Q
  exact isAffine_of_isAffineHom (C₀).X.hom

attribute [local instance] intersection_affine intersection_finite intersection_aff

/-- The pullback on rational points, with its topology, is the subgroup in the
left quotient of the chart. -/
private theorem intersection_points :
    ∃ e : rationalPoints C₀ ≃ₜ* H₀, ∀ x, (e x).val.val = rationalPoints.map k₀ x := by
  let f := rationalPoints.map k₀
  have : IsClosedImmersion (k₀).hom.hom.left := intersection_closed P Q
  have he : IsClosedEmbedding f := isClosedEmbedding_rationalPointMap F (k₀).hom.hom
  have hr (x : rationalPoints X.G) : x ∈ f.range ↔ x ∈ P.L.chart.U ∧ x ∈ Q.L.chart.U := by
    rw [P.L.range, Q.L.range]
    change x ∈ (SubgroupFunctor.range k₀).carrier (Over.mk (𝟙 _)) ↔ _
    rw [range_subgroupIntersectionHom]
    rfl
  have h (x : rationalPoints C₀) := (hr (f x)).mp ⟨x, rfl⟩
  let g := (f.codRestrict Q.L.chart.U (fun x => (h x).2)).codRestrict H₀ (fun x => (h x).1)
  have hg : Function.Bijective g := by
    refine ⟨fun x y heq => he.injective (congrArg (fun z : H₀ => z.val.val) heq), ?_⟩
    intro y
    obtain ⟨x, hx⟩ := (hr y.val.val).mpr ⟨y.property, y.val.property⟩
    exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  let e := MulEquiv.ofBijective g hg
  have hInd : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp
    (IsInducing.subtypeVal.of_comp_iff.mp he.isInducing)
  exact ⟨{ e, e.toEquiv.toHomeomorphOfIsInducing hInd with }, fun _ => rfl⟩

private theorem preserves (hj : P.L.chart.j = Q.L.chart.j) (m : rationalPoints M.G) :
    ∀ w : Q.L.chart.U, Q.L.chart.adU m w ∈ H₀ ↔ w ∈ H₀ := by
  intro w
  change (Q.L.chart.adU m w).val ∈ P.L.chart.U ↔ w.val ∈ P.L.chart.U
  rw [Q.L.chart.restrict, ← hj]
  constructor
  · intro hw
    obtain ⟨y, hy⟩ := (P.L.chart.adU m).surjective ⟨_, hw⟩
    have he : y.val = w.val := ((rationalTwist X.α).ad (P.L.chart.j m)).injective
      ((P.L.chart.restrict m y).symm.trans (congrArg Subtype.val hy))
    rw [← he]
    exact y.property
  · intro hw
    rw [← show (P.L.chart.adU m ⟨w.val, hw⟩).val = _ from P.L.chart.restrict m ⟨w.val, hw⟩]
    exact Subtype.property _

set_option maxHeartbeats 1200000 in
private theorem radical_positive [CharZero F] :
    PositivePart (Lie.targetMapLinear (P.L.levi ≫ P.L.incl) F).range
      (Lie.targetMapLinear i₁ F).range := by
  let : IsAffineHom P.L.P.X.hom := P.L.rational.isAffineHom
  obtain ⟨ψ, _, _, hzero, hpos, _⟩ := leviCocharacterLieWeights F X.G P.L.P M.G P.L.U
    P.L.incl P.L.radical P.L.levi P.L.reductive P.L.parabolic P.L.unipotent P.L.rational
  let χ := ψ ≫ P.L.levi ≫ P.L.incl
  have := Lie.hasCentralRadical_of_isConnectedReductive X.G P.L.reductive
  rw [← hzero, ← hpos]
  exact of_grading (Lie.cocharacterLieVector χ) (fun n => weightSpace χ (Gm.powerHom _ n))
    (Lie.mem_weightSpace_powerHom_iff χ) (Lie.iSup_weightSpace_powerHom_eq_top χ)

set_option maxHeartbeats 1200000 in
/-- The forward Haar character on the intersection is the product of the two roots. -/
private theorem intersection_character [CharZero F] [LocallyCompactSpace H₀]
    (hi : P.L.levi ≫ P.L.incl = Q.L.levi ≫ Q.L.incl)
    (hj : P.L.chart.j = Q.L.chart.j) (m : rationalPoints M.G) :
    mulEquivHaarChar (subgroupAutomorphism H₀ (Q.L.chart.adU m) (preserves P Q hj m)) =
      P.L.chart.root m * Q.L.chart.root m := by
  let g := adjointAt X.α (Q.L.chart.j m)
  have ha : (P.L.action m).hom ≫ i₁ = i₁ ≫ g.hom := by
    rw [P.L.square, hj]
  have hb : (Q.L.action m).hom ≫ i₂ = i₂ ≫ g.hom := Q.L.square m
  obtain ⟨c, h₁, h₂, hc⟩ := intersection_action i₁ i₂ _ _ _ ha hb
  have hu := radical_positive P
  rw [hi] at hu
  have hd := intersection_det i₁ i₂ (radical_closed P) (radical_closed Q) _ hu
    (radical_positive Q) _ _ _ ha hb c h₁ h₂
  have hun : IsUnipotent C₀ := unipotentClosedSubgroup F P.L.U C₀
    (subgroupIntersectionFst i₁ i₂) (isClosedSubgroup_subgroupIntersectionFst i₁ (radical_closed Q))
    P.L.unipotent.1.isUnipotent
  obtain ⟨e, he⟩ := intersection_points P Q
  let φ := subgroupAutomorphism H₀ (Q.L.chart.adU m) (preserves P Q hj m)
  have heq (x) : φ (e x) = e (rationalPoints.map c.hom x) := by
    apply Subtype.ext
    apply Subtype.ext
    change (Q.L.chart.adU m (e x).val).val = _
    rw [Q.L.chart.restrict, rationalTwist_ad_eq, he, he]
    change rationalPoints.map g.hom (rationalPoints.map k₀ x) = _
    simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hc]
  rw [unipotent_haar Measure.haar hun c e φ heq]
  let v := LocalField.residueNormalizedAbsoluteValue F
  have hr (L : SourceLevi X M) : L.L.chart.root m ^ 2 = L.L.modulus m :=
    (leviJacobian X.G M.G X.α M.α L.L).1 m
  have hsq := congrArg (fun x => (v x).toNNReal) hd
  rw [map_mul, map_pow, Real.toNNReal_mul (v.nonneg _), Real.toNNReal_pow (v.nonneg _)] at hsq
  have h : (P.L.chart.root m * Q.L.chart.root m) ^ 2 =
      (v (Lie.targetMapLinear c.hom F).det).toNNReal ^ 2 := by
    rw [mul_pow, hr, hr]
    exact hsq
  simpa only [NNReal.sqrt_sq] using (congrArg NNReal.sqrt h).symm

end Charts

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {dg : Measure G} [dg.IsHaarMeasure]

/-- Inverting the automorphism reverses the ratio of the subgroup and ambient
Haar characters. The additional right translation preserves the Weil measure. -/
private theorem inverse_quotient (H : Subgroup G) [LocallyCompactSpace H]
    (ν₀ : OrbitMeasure dg H) (α : G ≃ₜ* G) (h : ∀ x, α x ∈ H ↔ x ∈ H) (u : G) :
    ∃ b : LeftQuotient H ≃ᵐ LeftQuotient H,
      (∀ w, b (leftQuotientMap H w) = leftQuotientMap H (α.symm w * u)) ∧
      ν₀.ν.map b = (mulEquivHaarChar α / mulEquivHaarChar (subgroupAutomorphism H α h)) • ν₀.ν := by
  have h' (x : G) : α.symm x ∈ H ↔ x ∈ H := by
    simpa only [α.apply_symm_apply] using (h (α.symm x)).symm
  let q := quotientAutomorphism H α.symm h'
  let t := rightTranslate H u
  refine ⟨(q.trans t).toMeasurableEquiv, fun _ => rfl, ?_⟩
  have : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace H := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : ν₀.dh.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hq := ν₀.compat.map_quotientAutomorphism H ν₀.closed α.symm h'
  have hs : subgroupAutomorphism H α.symm h' = (subgroupAutomorphism H α h).symm := by
    ext x
    rfl
  rw [hs, mulEquivHaarChar_symm, mulEquivHaarChar_symm, inv_div_inv] at hq
  change ν₀.ν.map (t ∘ q) = _
  rw [← Measure.map_map t.continuous.measurable q.continuous.measurable, hq,
    Measure.map_smul _ t.continuous.measurable.aemeasurable,
    (ν₀.compat.right_invariant u).map_eq, ENNReal.smul_def]

end Quotient
end RadicalBalance

open RadicalBalance

/-- The left quotient measure changes by the ratio of the two half-moduli. -/
theorem twistedRadicalQuotient : TwistedRadicalQuotientStatement := by
  intro F _ _ _ _ _ X M P Q hi hj ν₀ m u
  let H := P.L.chart.U.subgroupOf Q.L.chart.U
  have : LocallyCompactSpace Q.L.chart.U := Q.L.chart.closed.locallyCompactSpace
  have : SecondCountableTopology Q.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace Q.L.chart.U :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : LocallyCompactSpace H := ν₀.closed.locallyCompactSpace
  have ha : mulEquivHaarChar (Q.L.chart.adU m) = Q.L.chart.root m ^ 2 := by
    apply haar_eq Q.L.chart.du
    rw [ENNReal.coe_pow]
    exact Q.L.chart.modulus m
  obtain ⟨b, hb, hν⟩ := inverse_quotient H ν₀ (Q.L.chart.adU m) (preserves P Q hj m) u
  refine ⟨b, hb, ?_⟩
  rw [hν, ha, intersection_character P Q hi hj m, sq,
    mul_div_mul_right _ _ (Q.L.chart.positive m).ne']

end Langlands.Stabilization.Local.WeightedPadic
