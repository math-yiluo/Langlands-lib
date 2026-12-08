import Langlands.Covering.KazhdanPatterson.KPCoverBorelTorus
import Langlands.Covering.KazhdanPatterson.KPEisensteinWeylParameters

/-! # Weyl transport of rational power-center characters -/

noncomputable section

universe u w

open Filter NumberField Topology
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme.GeneralLinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension) (s : Equiv.Perm (Fin r))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "H" => kpRationalPowerCenterSubgroup D c σ
local notation "γ" => σ.comp (diagonalMatrixUnits K)
local notation "w" => σ (permGL K s)

omit [NeZero n] in
private theorem kpInverseWeylConjugation_rationalDiagonal (t : Fin r → Kˣ) :
    w⁻¹ * γ t * w = γ (t ∘ s) := by
  change (σ (permGL K s))⁻¹ * σ (diagonalMatrixUnits K t) * σ (permGL K s) =
    σ (diagonalMatrixUnits K (t ∘ s))
  rw [← map_inv, ← map_mul, ← map_mul, permGL_inv_mul_diagonalMatrixUnits_mul]

omit [NeZero n] in
private theorem kpRationalDiagonal_mem_normalizer :
    w ∈ Subgroup.normalizer ((γ).range : Set E) := by
  suffices hi : w⁻¹ ∈ Subgroup.normalizer ((γ).range : Set E) by
    simpa only [inv_inv] using (Subgroup.normalizer ((γ).range : Set E)).inv_mem hi
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t ∘ s, ?_⟩
    change γ (t ∘ s) = w⁻¹ * γ t * (w⁻¹)⁻¹
    rw [inv_inv, kpInverseWeylConjugation_rationalDiagonal D σ s]
  · rintro ⟨t, rfl⟩
    refine ⟨γ (t ∘ s.symm), ⟨_, rfl⟩, ?_⟩
    change w⁻¹ * γ (t ∘ s.symm) * (w⁻¹)⁻¹ = γ t
    rw [inv_inv, kpInverseWeylConjugation_rationalDiagonal D σ s]
    congr 1
    funext j
    exact congrArg t (s.symm_apply_apply j)

/-- Every lifted permutation normalizes the rational power-center subgroup. -/
theorem kpRationalPowerCenter_weyl_mem_normalizer
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) :
    w ∈ Subgroup.normalizer (H : Set E) := by
  have hm : w ∈ Subgroup.normalizer (M : Set E) :=
    ((isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ s 1
      (kpEisensteinWeylCharacter D c σ hσ s 1)).mpr rfl).choose
  exact Subgroup.inf_normalizer_le_normalizer_sup (γ).range M
    ⟨kpRationalDiagonal_mem_normalizer D σ s, hm⟩

private def kpInverseWeylConjugationRationalPowerCenter
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) : MulAut H :=
  (H).normalizerMonoidHom
    (⟨w, kpRationalPowerCenter_weyl_mem_normalizer D c σ s hσ⟩ : Subgroup.normalizer (H : Set E))⁻¹

private theorem kpInverseWeylConjugationRationalPowerCenter_apply
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (h : H) :
    (kpInverseWeylConjugationRationalPowerCenter D c σ s hσ h : E) = w⁻¹ * h * w := by
  change w⁻¹ * h * (w⁻¹)⁻¹ = _
  rw [inv_inv]

/-- Conjugate a rational power-center character by the inverse of the lifted permutation. -/
def kpRationalPowerCenterWeylCharacter (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (χ : H →* ℂˣ) : H →* ℂˣ :=
  χ.comp (kpInverseWeylConjugationRationalPowerCenter D c σ s hσ).toMonoidHom

theorem isConjugateCharacter_kpRationalPowerCenterWeylCharacter
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) (χ : H →* ℂˣ) :
    IsConjugateCharacter w χ (kpRationalPowerCenterWeylCharacter D c σ s hσ χ) :=
  ⟨kpRationalPowerCenter_weyl_mem_normalizer D c σ s hσ, rfl⟩

set_option maxHeartbeats 1300000 in
/-- The Weyl conjugate of a rational extension extends the conjugate power-center
character and stays trivial on the rational diagonal lift. -/
theorem IsKPRationalExtension.weyl
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) {ω ω' : M →* ℂˣ} {χ : H →* ℂˣ}
    (hχ : IsKPRationalExtension D c σ ω χ) (hω : IsConjugateCharacter w ω ω') :
    IsKPRationalExtension D c σ ω' (kpRationalPowerCenterWeylCharacter D c σ s hσ χ) := by
  let F := kpInverseWeylConjugationRationalPowerCenter D c σ s hσ
  let C := (M).normalizerMonoidHom (⟨w, hω.choose⟩ : Subgroup.normalizer (M : Set E))⁻¹
  have hC (m : M) : (C m : E) = w⁻¹ * m * w := by
    change w⁻¹ * m * (w⁻¹)⁻¹ = _
    rw [inv_inv]
  have hF := kpInverseWeylConjugationRationalPowerCenter_apply D c σ s hσ
  refine ⟨fun m => ?_, fun t h hh => ?_⟩
  · let hm : H := ⟨m, Subgroup.mem_sup_right m.property⟩
    let hm' : H := ⟨C m, Subgroup.mem_sup_right (C m).property⟩
    have he : F hm = hm' := Subtype.ext ((hF hm).trans (hC m).symm)
    change χ (F hm) = ω' m
    rw [he]
    exact (hχ.1 (C m)).trans (hω.apply_eq (hC m)).symm
  · let h' : H := ⟨γ (t ∘ s), Subgroup.mem_sup_left ⟨t ∘ s, rfl⟩⟩
    have he : F h = h' := by
      apply Subtype.ext
      rw [hF h, hh]
      exact kpInverseWeylConjugation_rationalDiagonal D σ s t
    change χ (F h) = 1
    rw [he]
    exact hχ.2 _ _ rfl

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

theorem continuous_kpRationalPowerCenterWeylCharacter
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x) {χ : H →* ℂˣ}
    (hχ : letI := D.adelicTopology; Continuous χ) :
    letI := D.adelicTopology
    Continuous (kpRationalPowerCenterWeylCharacter D c σ s hσ χ) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  apply hχ.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun h : H => (kpInverseWeylConjugationRationalPowerCenter D c σ s hσ h : E))
  simp_rw [kpInverseWeylConjugationRationalPowerCenter_apply]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

end Langlands.KazhdanPatterson
