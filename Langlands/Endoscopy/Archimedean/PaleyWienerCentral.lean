import Langlands.Endoscopy.Archimedean.PaleyWienerSpace

/-! # Restriction and extension at central parameter zero -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- A function of the additional central variables with value one at the origin. -/
structure CentralProfile (c : ℕ) where
  radius : Radius
  value : Parameter c → ℂ
  entire : Differentiable ℂ value
  normalized : value 0 = 1
  bound : ∀ N : ℕ, SliceBound radius N value

/-- Coordinates for the downstairs and upstairs families in a central extension.
Only the indices of the downstairs family need a parameter decomposition. -/
structure CentralSplit {I J : Type*} (P : Data I) (Q : Data J) (c : ℕ) where
  index : I ↪ J
  coord : ∀ i, Parameter (Q.dim (index i)) ≃L[ℂ] Parameter (P.dim i) × Parameter c
  orthogonal : ∀ i w, ‖w‖ ^ 2 = ‖(coord i w).1‖ ^ 2 + ‖(coord i w).2‖ ^ 2
  real : ∀ i w, coord i (realPart w) = (realPart (coord i w).1, realPart (coord i w).2)
  K : ℝ≥0
  one_le : 1 ≤ (K : ℝ)
  down : ∀ i, 1 + (P.size i : ℝ) ≤ K * (1 + (Q.size (index i) : ℝ))
  up : ∀ i, 1 + (Q.size (index i) : ℝ) ≤ K * (1 + (P.size i : ℝ))

/-- The restriction at zero and extension by product split continuously. The
restriction preserves radii. Extension adds at most the radius of the profile. -/
def PaleyWienerCentralStatement : Prop :=
  ∀ {I J : Type*} {P : Data I} {Q : Data J} {c : ℕ} (S : CentralSplit P Q c)
    (φ : CentralProfile c),
    ∃ (D : Q.Space →L[ℂ] P.Space) (U : P.Space →L[ℂ] Q.Space),
      Function.LeftInverse D U ∧
      (∀ f i x, P.read (D f) i x = Q.read f (S.index i) ((S.coord i).symm (x, 0))) ∧
      (∀ f i w, Q.read (U f) (S.index i) w =
        φ.value (S.coord i w).2 * P.read f i (S.coord i w).1) ∧
      (∀ f j, j ∉ Set.range S.index → Q.read (U f) j = 0) ∧
      ∀ r : Radius,
        (∀ f, Q.Full r (Q.read f) → P.Full r (P.read (D f))) ∧
        (∀ f, P.Full r (P.read f) → Q.Full (r.val + φ.radius.val) (Q.read (U f)))

end Langlands.Endoscopy.Archimedean.PW
