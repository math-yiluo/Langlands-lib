import Langlands.Covering.GenuineEisensteinContinuation
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.GroupScheme.Reductive.GeneralLinearWeyl

/-! # Weyl transport of the Kazhdan–Patterson inducing characters -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NumberField
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

private theorem permGL_eq_permutation {R : Type u} [CommRing R] {r : ℕ}
    (w : Equiv.Perm (Fin r)) :
    GroupScheme.GeneralLinear.permGL R w = permutation r R w := by
  apply Units.ext
  ext i j
  rw [GroupScheme.GeneralLinear.coe_permGL, permutation_entry]
  simp [GroupScheme.GeneralLinear.permMatrix, eq_comm]

private theorem permutation_conj_diagonalMatrixUnits {R : Type u} [CommRing R] {r : ℕ}
    (w : Equiv.Perm (Fin r)) (t : Fin r → Rˣ) :
    permutation r R w * GroupScheme.GeneralLinear.diagonalMatrixUnits R t *
        (permutation r R w)⁻¹ =
      GroupScheme.GeneralLinear.diagonalMatrixUnits R (fun i => t (w⁻¹ i)) := by
  apply Units.ext
  ext i j
  rw [permutation_conjugate_entry]
  simp only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply,
    (w⁻¹).injective.eq_iff]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- The permutation matrices in the cover, through the specified rational splitting. -/
def kpEisensteinWeylLift : Equiv.Perm (Fin r) →* D.cocycle.Extension :=
  σ.comp (permutation r K)

omit [NeZero n] in
theorem kpEisensteinWeylLift_apply (w : Equiv.Perm (Fin r)) :
    kpEisensteinWeylLift D σ w = σ (GroupScheme.GeneralLinear.permGL K w) := by
  rw [permGL_eq_permutation]
  rfl

include hσ in
private theorem project_kpEisensteinWeylLift (w : Equiv.Perm (Fin r)) :
    kpNumberFieldAdelicProjection D (kpEisensteinWeylLift D σ w) =
      permutation r (Adeles K) w := by
  rw [kpEisensteinWeylLift_apply, hσ]
  change Matrix.GeneralLinearGroup.map _ _ = _
  rw [GroupScheme.GeneralLinear.map_permGL, permGL_eq_permutation]

include hσ in
private theorem kpEisensteinWeylLift_mem_normalizer (w : Equiv.Perm (Fin r)) :
    kpEisensteinWeylLift D σ w ∈ Subgroup.normalizer (kpPowerCenterPreimage D c : Set _) := by
  let g := kpEisensteinWeylLift D σ
  have hconj (v : Equiv.Perm (Fin r)) (m : D.cocycle.Extension)
      (hm : m ∈ kpPowerCenterPreimage D c) :
      g v * m * (g v)⁻¹ ∈ kpPowerCenterPreimage D c := by
    obtain ⟨t, ⟨δ, hδ, ht⟩, hdiag⟩ := hm
    change GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) t =
      kpNumberFieldAdelicProjection D m at hdiag
    change kpNumberFieldAdelicProjection D (g v * m * (g v)⁻¹) ∈ kpPowerCenterImage K r n c
    rw [map_mul, map_mul, map_inv, project_kpEisensteinWeylLift D σ hσ, ← hdiag,
      permutation_conj_diagonalMatrixUnits]
    exact ⟨fun i => t (v⁻¹ i), ⟨δ, hδ, fun i => ht (v⁻¹ i)⟩, rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro m
  refine ⟨hconj w m, fun h => ?_⟩
  simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    using hconj w⁻¹ (g w * m * (g w)⁻¹) h

local notation "M" => kpPowerCenterPreimage D c
local notation "Ω" => (M →* ℂˣ)

private def kpInverseWeylConjugation (w : Equiv.Perm (Fin r)) : MulAut M :=
  Subgroup.normalizerMonoidHom M (⟨kpEisensteinWeylLift D σ w,
    kpEisensteinWeylLift_mem_normalizer D c σ hσ w⟩ : Subgroup.normalizer (M : Set _))⁻¹

private theorem coe_kpInverseWeylConjugation (w : Equiv.Perm (Fin r)) (m : M) :
    (kpInverseWeylConjugation D c σ hσ w m : D.cocycle.Extension) =
      (kpEisensteinWeylLift D σ w)⁻¹ * m * kpEisensteinWeylLift D σ w := by
  change (kpEisensteinWeylLift D σ w)⁻¹ * m * ((kpEisensteinWeylLift D σ w)⁻¹)⁻¹ = _
  rw [inv_inv]

/-- The Weyl action on a character of the preimage of the power-center torus. -/
def kpEisensteinWeylCharacter (w : Equiv.Perm (Fin r)) (ω : Ω) : Ω :=
  ω.comp (kpInverseWeylConjugation D c σ hσ w).toMonoidHom

theorem isConjugateCharacter_iff_kpEisensteinWeylCharacter
    (w : Equiv.Perm (Fin r)) (ω ω' : Ω) :
    IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω' ↔
      ω' = kpEisensteinWeylCharacter D c σ hσ w ω := by
  rw [← kpEisensteinWeylLift_apply D σ]
  exact ⟨fun ⟨_, h⟩ => h,
    fun h => ⟨kpEisensteinWeylLift_mem_normalizer D c σ hσ w, h⟩⟩

@[simp]
theorem kpEisensteinWeylCharacter_one (ω : Ω) :
    kpEisensteinWeylCharacter D c σ hσ 1 ω = ω := by
  apply MonoidHom.ext
  intro m
  change ω (kpInverseWeylConjugation D c σ hσ 1 m) = ω m
  apply congrArg ω
  apply Subtype.ext
  simp only [coe_kpInverseWeylConjugation, map_one, inv_one, one_mul, mul_one]

theorem kpEisensteinWeylCharacter_mul (u w : Equiv.Perm (Fin r)) (ω : Ω) :
    kpEisensteinWeylCharacter D c σ hσ (u * w) ω =
      kpEisensteinWeylCharacter D c σ hσ u (kpEisensteinWeylCharacter D c σ hσ w ω) := by
  apply MonoidHom.ext
  intro m
  change ω (kpInverseWeylConjugation D c σ hσ (u * w) m) =
    ω (kpInverseWeylConjugation D c σ hσ w (kpInverseWeylConjugation D c σ hσ u m))
  apply congrArg ω
  apply Subtype.ext
  simp only [coe_kpInverseWeylConjugation, map_mul, mul_inv_rev, mul_assoc]

/-- The real exponent of a Weyl-conjugate character is permuted by the same permutation. -/
theorem IsKPEisensteinExponent.weyl {ω : Ω} {l : Fin r → ℝ}
    (hω : IsKPEisensteinExponent D c ω l) (w : Equiv.Perm (Fin r)) :
    IsKPEisensteinExponent D c (kpEisensteinWeylCharacter D c σ hσ w ω)
      (fun i => l (w⁻¹ i)) := by
  intro m t ht
  have hp : kpNumberFieldAdelicProjection D (kpInverseWeylConjugation D c σ hσ w m) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (fun i => t (w i)) := by
    rw [coe_kpInverseWeylConjugation, map_mul, map_mul, map_inv,
      project_kpEisensteinWeylLift D σ hσ, ht]
    simpa only [map_inv, inv_inv] using permutation_conj_diagonalMatrixUnits w⁻¹ t
  change ‖(ω (kpInverseWeylConjugation D c σ hσ w m) : ℂ)‖ = _
  rw [hω _ _ hp]
  exact Fintype.prod_equiv w _ _ fun i => by
    simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

section Continuous

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  {ε : A →* ℂˣ}

include hOpen in
/-- Weyl conjugation preserves continuity, the coefficient character, and the rational
diagonal triviality required of a Kazhdan–Patterson inducing character. -/
theorem IsKPEisensteinCharacter.weyl {ω : Ω}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (w : Equiv.Perm (Fin r)) :
    IsKPEisensteinCharacter D c σ ε (kpEisensteinWeylCharacter D c σ hσ w ω) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  let C := kpInverseWeylConjugation D c σ hσ w
  have hcont : Continuous C := by
    apply Continuous.subtype_mk
    change Continuous (fun m : M => (kpInverseWeylConjugation D c σ hσ w m :
      D.cocycle.Extension))
    simp only [coe_kpInverseWeylConjugation]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  refine ⟨hω.1.comp hcont, ?_, ?_⟩
  · intro a
    let m : M := ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D c a⟩
    have hfix : C m = m := by
      apply Subtype.ext
      rw [coe_kpInverseWeylConjugation]
      change (kpEisensteinWeylLift D σ w)⁻¹ * inl D.cocycle a * kpEisensteinWeylLift D σ w = _
      rw [Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center a), mul_assoc,
        inv_mul_cancel, mul_one]
    change ω (C m) = ε a
    rw [hfix]
    exact hω.2.1 a
  · intro t m hm
    change ω (C m) = 1
    apply hω.2.2 (fun i => t (w i))
    rw [coe_kpInverseWeylConjugation, hm]
    change (σ (permutation r K w))⁻¹ * σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) *
      σ (permutation r K w) = _
    simpa only [map_mul, map_inv, inv_inv] using
      congrArg σ (permutation_conj_diagonalMatrixUnits w⁻¹ t)

end Continuous

end Langlands.KazhdanPatterson
