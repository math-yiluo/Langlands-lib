import Langlands.Stabilization.Local.Weighted.EndoscopicIndex

/-! # Kernel formula and transitivity of local endoscopic coefficients -/

namespace Langlands.Stabilization.Local.Weighted

universe u

/-- MW II.1.10 and II.1.12(1)–(2), and the coefficient identity of II.2.5. -/
def EndoscopicIndexLaws : Prop :=
  (∀ m g, endoscopicFactor False m g = 0) ∧
  (∀ g, endoscopicFactor True 1 g = (g : ℂ)⁻¹) ∧
  (∀ m l g : ℕ, l ≠ 0 → ∀ (ellL ellG : Prop), (ellG → ellL) →
    endoscopicFactor ellG m g =
      endoscopicFactor ellL m l * endoscopicFactor ellG l g) ∧
  ∀ (T : Type u) [CommGroup T] (M M' G G' : Subgroup T),
    G ≤ M → G' ≤ M' → (M ⊓ M') ⊔ G' = M' →
    let φ := centerQuotientMap M M' G G'
    Function.Surjective φ ∧
    Nat.card φ.ker = (G ⊓ G' : Subgroup T).relIndex ((M ⊓ M') ⊓ G') ∧
    centerIndex G G' = Nat.card φ.ker * centerIndex M M' ∧
    (centerIndex G G' ≠ 0 →
      endoscopicFactor True (centerIndex M M') (centerIndex G G') =
        (Nat.card φ.ker : ℂ)⁻¹)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EndoscopicIndexLaws
