import Langlands.Ngo.Counting.LieCosetAction
import Langlands.Ngo.Counting.LieIntegralTestProof

/-! # Descent of the centralizer action to the integral Lie cosets -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Counting
open Endoscopy.StableOrbit TwistedCoset
universe u

attribute [local instance] RelativeVector.affine
open Langlands.AlgebraicGeometry.PointTopology

namespace LieCosets

variable {H B J P : Type u} [Group H] [MulAction H B] [Group J] [Group P]
  (U : Subgroup H) (y : B) (D : Set B)

private theorem cosetAction (c : J ≃* stabilizer H y) (φ : J →* P)
    (hs : Function.Surjective φ)
    (hker : ∀ g : H, g⁻¹ • y ∈ D → ∀ j ∈ φ.ker, g⁻¹ * (c j).val * g ∈ U) :
    ∃ a : MulAction P ↥(locus U y D),
      letI := a
      ∀ j (m : ↥(locus U y D)), (φ j • m).val = (c j).val • m.val := by
  let X := ↥(locus U y D)
  have same (j k : J) (h : φ j = φ k) (m : X) :
      (c j).val • m.val = (c k).val • m.val := by
    obtain ⟨g, hg, hy⟩ := m.property
    rw [← hg]
    apply QuotientGroup.eq.mpr
    have h' : j⁻¹ * k ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    change ((c j).val * g)⁻¹ * ((c k).val * g) ∈ U
    simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev,
      mul_assoc] using hker g hy _ h'
  let r : P → J := fun p => (hs p).choose
  have hr (p) : φ (r p) = p := (hs p).choose_spec
  let act : P → X → X := fun p m => ⟨(c (r p)).val • m.val, by
    obtain ⟨g, hg, hy⟩ := m.property
    refine ⟨(c (r p)).val * g, ?_, ?_⟩
    · rw [← hg]; rfl
    · rw [mul_inv_rev, mul_smul, show (c (r p)).val⁻¹ • y = y from (c (r p))⁻¹.property]
      exact hy⟩
  have hact (j) (m : X) : (act (φ j) m).val = (c j).val • m.val := same _ _ (hr _) m
  refine ⟨{ smul := act, one_smul := ?_, mul_smul := ?_ }, hact⟩
  · intro p q m
    obtain ⟨j, rfl⟩ := hs p
    obtain ⟨k, rfl⟩ := hs q
    apply Subtype.ext
    change (act (φ j * φ k) m).val = (act (φ j) (act (φ k) m)).val
    rw [← map_mul, hact, hact, hact, map_mul, Subgroup.coe_mul, mul_smul]
  · intro m
    apply Subtype.ext
    change (act 1 m).val = m.val
    rw [← map_one φ, hact, map_one, Subgroup.coe_one, one_smul]

private theorem permutation (σ : H ≃* H) (hu : ∀ g, σ g ∈ U ↔ g ∈ U)
    (hd : ∀ g : H, (σ g)⁻¹ • y ∈ D ↔ g⁻¹ • y ∈ D) :
    ∃ τ : ↥(locus U y D) ≃ ↥(locus U y D),
      ∀ (m : ↥(locus U y D)) (g : H), m.val = QuotientGroup.mk g →
        (τ m).val = QuotientGroup.mk (σ g) := by
  let e : H ⧸ U ≃ H ⧸ U := Quotient.congr σ.toEquiv (by
    intro g h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    exact (hu (g⁻¹ * h)).symm.trans (by rw [map_mul, map_inv]; rfl))
  have he (g : H) : e (QuotientGroup.mk g) = QuotientGroup.mk (σ g) := rfl
  have h (q : H ⧸ U) : q ∈ locus U y D ↔ e q ∈ locus U y D := by
    constructor
    · rintro ⟨g, rfl, hg⟩
      exact ⟨σ g, rfl, (hd g).mpr hg⟩
    · rintro ⟨g, hq, hg⟩
      obtain ⟨g, rfl⟩ := σ.surjective g
      exact ⟨g, e.injective ((he g).trans hq), (hd g).mp hg⟩
  refine ⟨e.subtypeEquiv h, fun m g hm => ?_⟩
  exact (congrArg e hm).trans (he g)

private theorem combined (σ : H ≃* H) (hu : ∀ g, σ g ∈ U ↔ g ∈ U)
    (hd : ∀ g : H, (σ g)⁻¹ • y ∈ D ↔ g⁻¹ • y ∈ D)
    (c : J ≃* stabilizer H y) (φ : J →* P) (hs : Function.Surjective φ)
    (s : P ≃* P) (t : J ≃* J) (ht : ∀ j, φ (t j) = s (φ j))
    (hc : ∀ j, (c (t j)).val = σ (c j).val)
    (hker : ∀ g : H, g⁻¹ • y ∈ D → ∀ j ∈ φ.ker, g⁻¹ * (c j).val * g ∈ U) :
    let X := ↥(locus U y D)
    ∃ (a : MulAction P X) (τ : X ≃ X),
      letI := a
      (∀ p m, τ (p • m) = s p • τ m) ∧
      (∀ (m : X) (g : H), m.val = QuotientGroup.mk g → (τ m).val = QuotientGroup.mk (σ g)) ∧
      ∀ j (m : X), (φ j • m).val = (c j).val • m.val := by
  intro X
  obtain ⟨a, ha⟩ := cosetAction U y D c φ hs hker
  obtain ⟨τ, hτ⟩ := permutation U y D σ hu hd
  refine ⟨a, τ, ?_, hτ, ha⟩
  intro p m
  obtain ⟨j, rfl⟩ := hs p
  obtain ⟨g, hg, _⟩ := m.property
  have h : (φ j • m).val = QuotientGroup.mk ((c j).val * g) := by rw [ha, ← hg]; rfl
  apply Subtype.ext
  rw [hτ _ _ h, ← ht, ha, hτ _ _ hg.symm, hc, map_mul]
  rfl

private theorem value_conjugate {R F L : Type u} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Field L] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    {G : GroupScheme (Spec (.of F))} (M : IntegralModel R F G)
    (V : RelativeVector M.group) (W : RelativeVector G) (ρ : L ≃ₐ[F] L)
    (z : cover F L ⟶ W.X) :
    lieModelValue M V W L (arrow F L ρ ≫ z) =
      (lieModelValue M V W L z).changeRing (ρ.toAlgHom.restrictScalars R) := by
  apply RingPoint.ext
  refine (ringPointBaseChangeEquiv_symm_left R F L V.X
    ((arrow F L ρ ≫ z) ≫ (M.lieGenericIso V W).inv)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (arrow F L ρ).left ≫ t)
    (ringPointBaseChangeEquiv_symm_left R F L V.X (z ≫ (M.lieGenericIso V W).inv)).symm)
  change (((arrow F L ρ).left ≫ z.left) ≫ (M.lieGenericIso V W).inv.left) ≫ _ =
    _ ≫ (z.left ≫ (M.lieGenericIso V W).inv.left) ≫ _
  erw [Category.assoc, Category.assoc, Category.assoc]

private theorem map_range {R A L : Type u} [CommRing R] [CommRing A] [Field L]
    [Algebra R A] [Algebra R L] (X : Over (Spec (.of R))) [IsAffine X.left]
    (f : A →ₐ[R] L) (hf : Function.Injective f) (s : L →ₐ[R] L)
    (hs : ∀ x, s x ∈ f.range ↔ x ∈ f.range) (p : RingPoint R X L) :
    p.changeRing s ∈ Set.range (RingPoint.changeRing f) ↔ p ∈ Set.range (RingPoint.changeRing f) := by
  rw [LieIntegralTest.mem_range_changeRing_iff X f hf, LieIntegralTest.mem_range_changeRing_iff X f hf,
    affineSchemePointEquiv_changeRing]
  exact forall_congr' fun a => hs _

end LieCosets

set_option maxHeartbeats 1600000 in
/-- The extended model test is stable under coefficient conjugation and its cosets
carry the equivariant Picard action when the integral centralizer acts trivially. -/
theorem lieCosetAction : LieCosetActionStatement.{u} := by
  intro F L _ _ _ _ _ _ ρ hρ G M V W H σ U D
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  let := galoisOnSections L W.X
  let := actionOnSections L W.adjointAction
  have hd (z : cover F L ⟶ W.X) : ρ • z ∈ D ↔ z ∈ D := by
    let f := IsScalarTower.toAlgHom ↥𝒪[F] ↥𝒪[L] L
    let _ : IsAffine V.X.left := isAffine_of_isAffineHom V.X.hom
    change lieModelValue M V W L (arrow F L ρ ≫ z) ∈ Set.range (RingPoint.changeRing f) ↔
      lieModelValue M V W L z ∈ Set.range (RingPoint.changeRing f)
    rw [LieCosets.value_conjugate]
    exact LieCosets.map_range V.X f (IsFractionRing.injective ↥𝒪[L] L) _ hρ _
  refine ⟨hd, ?_⟩
  intro x J t N y c s hker
  have hu (g : H) : σ g ∈ U ↔ g ∈ U := by
    have h := M.mem_baseChange_coefficientIntegralPoints_conjugate_iff ↥𝒪[L] L ρ hρ g
    rw [IntegralModel.coefficientIntegralPoints_eq_map] at h
    exact h
  have ht (g : H) : (σ g)⁻¹ • y ∈ D ↔ g⁻¹ • y ∈ D := by
    have he : ρ • (g⁻¹ • y) = (σ g)⁻¹ • y := by
      have a : ρ • y = y := (fixedSection L x).property ρ
      rw [← map_inv]
      exact (W.adjointAction.naturality (arrow F L ρ) g⁻¹ y).trans
        (congrArg (fun z => σ g⁻¹ • z) a)
    rw [← he, hd]
  refine LieCosets.combined U y D σ hu ht c (picardClass N L) (picardClass_surjective N L)
    s (rationalConjugate F L J.toGrp ρ) (picardAut_class N L ρ hρ) ?_ ?_
  · intro j
    change (coefficientStabilizerEquiv L W.adjointAction x t
      (baseChangeCoeffEquiv F L J.toGrp (rationalConjugate F L J.toGrp ρ j))).val = _
    rw [baseChangeCoeffEquiv_rationalConjugate]
    exact coefficientStabilizerEquiv_conjugate L W.adjointAction x t ρ _
  · intro g hg j hj
    exact hker g hg j ((picardClass_eq_one N L j).mp hj)

end Langlands.Ngo.Counting
