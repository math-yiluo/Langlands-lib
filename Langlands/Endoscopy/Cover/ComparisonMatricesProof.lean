import Langlands.Endoscopy.Cover.ComparisonMatrices

/-! # Computing the ratio of the two sections on the common dual torus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Cover
open TransferFactor Data Parameter

private theorem coordinates_of_embedding {W Γ X Y ι : Type*} [Group W] [Group Γ]
    [AddCommGroup X] [AddCommGroup Y] [Fintype ι] {n : ℕ}
    {B : Subgroup (ComplexGL n × W)} {P : RootPairing ι ℤ X Y} {b : P.Base}
    {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ}
    {χ : X → W → ℂˣ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : ι → Multiplicative ℂ →* ComplexGL n} {s c : W → ComplexGL n}
    (hc : IsChiEmbedding B P b ρX ρY q χ j x s c) :
    ∃ r m, ChiCoordinates B P b ρX ρY q χ j x s c r m := by
  obtain ⟨hχ, Λ, S, v₀, v₁, hchoice, h⟩ := hc
  choose ω m hm he using h
  exact ⟨_, m, hχ, ⟨Λ, S, v₀, v₁, hchoice, rfl⟩, fun w => ⟨ω w, hm w⟩, he⟩

private theorem section_ratio {A B : Type*} [CommGroup A] [Group B]
    (j : A →* B) (g h : B) (rG rH c r : A)
    (he : j rH * h = j c * (j rG * g)) :
    j r * h * g⁻¹ = j (rG / rH * c * r) := by
  have h' := congrArg (fun b => (j rH)⁻¹ * b) he
  rw [inv_mul_cancel_left] at h'
  rw [h', show rG / rH * c * r = r * (rH⁻¹ * (c * rG)) by rw [div_eq_mul_inv]; ac_rfl]
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel, mul_one]

/-- The Weil section formula of Kaletha (4.5.1), for all admissible representatives. -/
theorem comparisonMatrices : ComparisonMatricesStatement := by
  intro W _ _ L a D Γ _ X _ Y _ ι _ ιH _ P b PH bH ρX ρY q χ j x xH s₀ sH cG cH c
    hG _ eG eH hc
  refine ⟨coordinates_of_embedding eG, coordinates_of_embedding eH, ?_⟩
  intro rG mG rH mH uG uH r₁ h g
  have ratio (w) : h w * (g w)⁻¹ = j ((rG / rH * c * r₁) w) := by
    apply section_ratio j (mG w * s₀ w) (mH w * sH w) (rG w) (rH w) (c w) (r₁ w)
    simpa only [uG.2.2.2 w, uH.2.2.2 w, mul_assoc] using hc w
  have eq : sectionParameter j h g = rG / rH * c * r₁ := by
    funext w
    unfold sectionParameter
    rw [ratio, Function.leftInverse_invFun hG.injective]
  refine ⟨fun w => ?_, eq, fun hm w => ?_⟩
  · rw [eq, ← ratio, inv_mul_cancel_right]
  · rw [eq, ← ratio]
    dsimp [h]
    rw [← mul_assoc, ← hm, mul_assoc (mH w)]

end Langlands.Endoscopy.Cover
