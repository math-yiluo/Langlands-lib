import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroHomotopy

/-! # Local identities for cup products under square-zero pullback -/

noncomputable section

universe u

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  {I : Ideal R} (hI : I * I = ⊥) (f₀ f₁ : A →ₐ[R] B)
  (h₁₀ : ∀ x, f₁ x - f₀ x ∈ I.map (algebraMap R B))

local notation "c₁₀" => contractDifferenceOne f₁ f₀ hI h₁₀

/-- On a triple intersection, the function component of the cup correction
is the alternating sum of the correction on its three pairs. -/
lemma squareZeroCup_function (f₂ : A →ₐ[R] B)
    (h₂₁ : ∀ x, f₂ x - f₁ x ∈ I.map (algebraMap R B))
    (h₂₀ : ∀ x, f₂ x - f₀ x ∈ I.map (algebraMap R B))
    (x₀₁ x₀₂ x₁₂ y₁₂ : A) (a₁ b₁ b₂ : Ω[A⁄R])
    (hx : x₁₂ - x₀₂ + x₀₁ = 0) (hy : b₂ - b₁ = dZero R A y₁₂) :
    let c₂₁ := contractDifferenceOne f₂ f₁ hI h₂₁
    let c₂₀ := contractDifferenceOne f₂ f₀ hI h₂₀
    (f₀ x₀₁ + c₁₀ a₁) * (f₁ y₁₂ + c₂₁ b₂) -
        (f₀ (x₀₁ * y₁₂) - c₁₀ (x₁₂ • b₂ - y₁₂ • a₁)) =
      -(f₁ x₁₂ * c₂₁ b₂) - (-(f₀ x₀₂ * c₂₀ b₂)) + -(f₀ x₀₁ * c₁₀ b₁) := by
  let c₂₁ := contractDifferenceOne f₂ f₁ hI h₂₁
  let c₂₀ := contractDifferenceOne f₂ f₀ hI h₂₀
  dsimp only
  have hm₁ : c₁₀ a₁ ∈ I.map (algebraMap R B) := contractDifferenceOne_mem _ _ hI h₁₀ _
  have hm₂ : c₁₀ b₂ ∈ I.map (algebraMap R B) := contractDifferenceOne_mem _ _ hI h₁₀ _
  have hm₃ : c₂₁ b₂ ∈ I.map (algebraMap R B) := contractDifferenceOne_mem _ _ hI h₂₁ _
  have hab : c₁₀ a₁ * c₂₁ b₂ = 0 := extendedIdeal_mul_eq_zero hI hm₁ hm₃
  have hxb : (f₁ x₁₂ - f₀ x₁₂) * c₁₀ b₂ = 0 := extendedIdeal_mul_eq_zero hI (h₁₀ x₁₂) hm₂
  have hxc : (f₁ x₁₂ - f₀ x₁₂) * c₂₁ b₂ = 0 := extendedIdeal_mul_eq_zero hI (h₁₀ x₁₂) hm₃
  have hdiff : f₁ y₁₂ - f₀ y₁₂ = c₁₀ b₂ - c₁₀ b₁ := by
    rw [← map_sub, hy]
    exact (contractDifferenceOne_d _ _ hI h₁₀ _).symm
  have htel : c₂₁ b₂ + c₁₀ b₂ = c₂₀ b₂ :=
    contractDifferenceOne_telescopes _ _ hI h₂₁ _ h₁₀ h₂₀ _
  have hx' : x₀₂ = x₀₁ + x₁₂ := by linear_combination -hx
  have hd : c₁₀ (x₁₂ • b₂ - y₁₂ • a₁) = f₁ x₁₂ * c₁₀ b₂ - f₁ y₁₂ * c₁₀ a₁ := by
    rw [map_sub, (c₁₀).map_smulₛₗ, (c₁₀).map_smulₛₗ]
    rfl
  rw [hd, map_mul, hx', map_add, ← htel]
  linear_combination f₀ x₀₁ * hdiff + hab + hxb + hxc

/-- On a pair intersection, the one-form part of the cup correction is the
relative derivative of the corresponding function correction. -/
lemma squareZeroCup_oneForm (x y : A) (a₀ a₁ b₁ : Ω[A⁄R])
    (ha : a₁ - a₀ = dZero R A x) (ha₁ : dOne R A a₁ = 0) (hb₁ : dOne R A b₁ = 0) :
    ((f₀ x + c₁₀ a₁) • mapOne f₁ b₁ - (f₀ y + c₁₀ b₁) • mapOne f₀ a₀) -
      (mapOne f₀ (x • b₁ - y • a₀) + contractDifferenceTwo f₁ f₀ hI h₁₀ (wedge a₁ b₁)) =
      dZero R B (f₀ x * c₁₀ b₁) := by
  have hZero : c₁₀ b₁ • dZero R B (c₁₀ a₁) = 0 :=
    smul_dZero_eq_zero hI (contractDifferenceOne_mem _ _ hI h₁₀ _) (contractDifferenceOne_mem _ _ hI h₁₀ _)
  have hA := mapOne_sub_eq_d_contract_of_closed f₁ f₀ hI h₁₀ ha₁
  have hB := mapOne_sub_eq_d_contract_of_closed f₁ f₀ hI h₁₀ hb₁
  have hAx : mapOne f₀ a₁ - mapOne f₀ a₀ = dZero R B (f₀ x) := by
    rw [← map_sub, ha]
    exact mapOne_d f₀ x
  have hDiffA : mapOne f₁ a₁ - mapOne f₀ a₀ = dZero R B (f₀ x) + dZero R B (c₁₀ a₁) := by
    rw [← hAx, ← hA]
    abel
  have hdx : dZero R B (f₀ x * c₁₀ b₁) =
      f₀ x • dZero R B (c₁₀ b₁) + c₁₀ b₁ • dZero R B (f₀ x) :=
    (KaehlerDifferential.D R B).leibniz _ _
  have hmap : mapOne f₀ (x • b₁ - y • a₀) = f₀ x • mapOne f₀ b₁ - f₀ y • mapOne f₀ a₀ := by
    rw [map_sub, (mapOne f₀).map_smulₛₗ, (mapOne f₀).map_smulₛₗ]
    rfl
  rw [hmap, contractDifferenceTwo_wedge, hdx]
  calc
    _ = f₀ x • (mapOne f₁ b₁ - mapOne f₀ b₁) + c₁₀ b₁ • (mapOne f₁ a₁ - mapOne f₀ a₀) := by
      simp only [smul_sub, add_smul]
      abel
    _ = _ := by rw [hB, hDiffA, smul_add, hZero, add_zero]

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
