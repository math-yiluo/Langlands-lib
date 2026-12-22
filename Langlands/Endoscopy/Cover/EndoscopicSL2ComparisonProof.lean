import Langlands.Endoscopy.Cover.EndoscopicSL2Comparison
import Langlands.Endoscopy.Cover.EndoscopicSL2WeilProof
import Langlands.Endoscopy.EllipticSL2.Orbital
import Langlands.Topology.ComplexCharacterExtension

/-! # The character quotient and transfer-factor identity on the elliptic pullback -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 LocalClassField
open scoped Classical MatrixGroups

variable {F : Type} [Field F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]
  (hl : LocalClasses d)

include hl in
theorem exists_chi : ∃ χ, IsChi d χ := by
  have hi : Function.Injective (scalarUnits d) := by
    intro x y e
    have he := congrArg Units.val e
    rw [scalarUnits_val, scalarUnits_val] at he
    exact Units.ext ((algebraMap F (Extension d)).injective he)
  obtain ⟨χ,hχ⟩ := Langlands.Topology.exists_complex_character_extension _ hi
    ((liftSign hl).comp (rootKernel d))
  refine ⟨χ, fun b => ?_⟩
  change ((χ.comp (scalarUnits d)) b : ℂ) = _
  rw [hχ, MonoidHom.comp_apply, liftSign_kernel, normWeight_unit]

omit [CharZero F] in
private theorem weight_inv (b : F) : (normWeight d b)⁻¹ = normWeight d b := by
  unfold normWeight
  split
  · unfold normSign
    split <;> simp
  · exact inv_zero

omit [CharZero F] in
private theorem class_inv (z : Torus d) (δ : SL(2,F)) : (classSign z δ)⁻¹ = classSign z δ := by
  unfold classSign
  split
  · unfold normSign
    split <;> simp
  · exact inv_zero

theorem withLift_eq (t : Fˣ) (p q : rootCover d) (δ : SL(2,F))
    (hpq : rootProjection d p = rootProjection d q) : withLift hl t p q δ = pinnedRoot t p δ := by
  have he : (pinnedRoot t q δ)⁻¹ = pinnedRoot t q δ := by
    unfold pinnedRoot
    split
    · rw [mul_inv, weight_inv, class_inv]
    · exact inv_zero
  rw [withLift, he]
  exact pinnedRoot_two_lifts hl t hpq δ

variable (u : Fˣ) (η χ : (Extension d)ˣ →* ℂˣ)

theorem mu_iff (ν : auxiliaryPullback d →* ℂˣ) : IsMu u η ν ↔ ν = auxiliaryMu η⁻¹ hl := by
  constructor
  · exact fun h => auxiliaryMu_unique _ hl ν h.1 h.2
  · rintro rfl
    exact ⟨auxiliaryMu_kernel _ hl, auxiliaryMu_section _ hl⟩

variable (hu : u ∉ normSubgroup d) (hχ : IsChi d χ)

include hu hχ in
private theorem parameter (y : (Extension d)ˣ) :
    thirdTwo d u χ η y = inverseRestriction χ (hilbertMap d y) * η⁻¹ y :=
  (weil F d u hu χ η hχ).2.2.2.2.2.2 y

include hu hχ in
theorem classicalValue_eq (s t : Fˣ) (δ : SL(2,F)) :
    (fun y => classicalValue u χ η s t y δ) =
      (pinnedAuxiliary η⁻¹ χ (inverseRestriction χ) s t δ).val := by
  funext y
  rw [pinnedAuxiliary, auxiliaryLift_apply, pinnedClassical]
  unfold classicalValue
  dsimp only
  split_ifs
  · rw [weight_inv, class_inv, parameter u η χ hu hχ, Units.val_mul]
    ring
  · rw [zero_mul]

include hu in
theorem quotient_eq (hχ : IsChi d χ) (p : auxiliaryPullback d) (q : rootCover d)
    (hpq : rootProjection d p.val.2 = rootProjection d q) :
    (rootChi hχ q : ℂ) * (thirdTwo d u χ η p.val.1 : ℂ) *
      (auxiliaryMu η⁻¹ hl p : ℂ)⁻¹ = invH hl p.val.2 q := by
  let p' : auxiliaryPullback d := ⟨(p.val.1,q), Eq.trans p.property hpq⟩
  have he : auxiliaryMu η⁻¹ hl p' = rootChi hχ q * thirdTwo d u χ η p.val.1 := by
    rw [parameter u η χ hu hχ]
    exact auxiliaryMu_rootChi _ hl hχ ((hχ.comparison_iff _).mpr rfl) p'
  rw [← Units.val_mul, ← he]
  change ((liftSign hl q * η⁻¹ p.val.1 : ℂˣ) : ℂ) *
    ((liftSign hl p.val.2 * η⁻¹ p.val.1 : ℂˣ) : ℂ)⁻¹ = _
  rw [Units.val_mul, Units.val_mul, mul_inv, mul_mul_mul_comm,
    mul_inv_cancel₀ (η⁻¹ p.val.1).ne_zero, mul_one]
  have hs : (liftSign hl p.val.2 : ℂ)⁻¹ = (liftSign hl p.val.2 : ℂ) :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, liftSign_sq])
  rw [hs]
  rfl

theorem comparison : ComparisonStatement := by
  intro F _ _ d _ hl
  refine ⟨exists_nonNorm hl, exists_chi hl, withLift_eq hl,
    fun t b δ => ⟨pinnedRoot_genuine hl t δ, fun p => pinnedRoot_change hl t b p δ⟩, ?_⟩
  intro u hu η μ
  refine ⟨mu_iff hl u η, ?_, ?_⟩
  · intro b
    rw [show μ = auxiliaryMu η⁻¹ hl from rfl, auxiliaryMu_center, lambdaOne]
    simp
  intro χ hχ s t δ D
  have hθ := (hχ.comparison_iff (inverseRestriction χ)).mpr rfl
  have hD : D = _ := classicalValue_eq u η χ hu hχ s t δ
  refine ⟨hD, ?_, ?_⟩
  · rw [hD]
    exact (auxiliarySpace_iff _ _).mp (pinnedAuxiliary η⁻¹ χ (inverseRestriction χ) s t δ).property
  intro p y x
  have hpin : D y = pinnedRoot t x δ * (μ p : ℂ) := by
    rw [hD]
    exact pinnedAuxiliary_comparison η⁻¹ hl hχ hθ s t p δ
  refine ⟨fun q h => quotient_eq hl u η χ hu hχ p q h, hpin, ?_, ?_⟩
  · intro L
    rw [hpin, whittakerRoot, mul_assoc]
  intro v L hL
  rw [hD, pinnedAuxiliary, auxiliaryLift_apply]
  calc
    _ = whittakerClassical χ (inverseRestriction χ) L s t (hilbertMap d y) δ *
        rootFactor v δ * (η⁻¹ y : ℂ) := by rw [whittakerClassical]; ring
    _ = _ := by rw [whittakerClassical_mul_rootFactor _ _ _ _ hl hχ hθ hL]; rfl

end Langlands.Endoscopy.Cover.EndoscopicSL2
