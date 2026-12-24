import Langlands.Endoscopy.Archimedean.PaleyWienerSpace
import Langlands.Endoscopy.Archimedean.LiftTwist
import Mathlib.Analysis.Normed.Affine.Isometry

/-! # Reindexing and imaginary translation of Paley–Wiener families -/

noncomputable section
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean.PW

/-- Pull back each slice by an affine isometry preserving the real-part norm.
The displacement of zero and change of index size have a common total bound. -/
structure AffineChange {I J : Type*} (P : Data I) (Q : Data J) where
  index : J → I
  arg : ∀ j, Parameter (Q.dim j) ≃ᵃⁱ[ℂ] Parameter (P.dim (index j))
  real_norm : ∀ j w, ‖realPart (arg j w)‖ = ‖realPart w‖
  bound : ℝ≥0
  change_le : ∀ j, |(P.size (index j) : ℝ) - Q.size j| + ‖arg j 0‖ ≤ bound

namespace AffineChange

variable {I J : Type*} {P : Data I} {Q : Data J} (A : AffineChange P Q)

/-- The translation of the spectral variable for an unchanged index set. -/
def shift (P : Data I) (z : ∀ i, imaginary (P.dim i)) (K : ℝ≥0)
    (hz : ∀ i, ‖(z i).val‖ ≤ K) : AffineChange P P where
  index := id
  arg i := AffineIsometryEquiv.constVAdd ℂ _ (z i).val
  real_norm i w := by
    change ‖realPart ((z i).val + w)‖ = ‖realPart w‖
    congr 1
    ext k : 1
    simp [realPart, (z i).property k]
  bound := K
  change_le i := by
    change |(P.size i : ℝ) - P.size i| + ‖(z i).val + 0‖ ≤ K
    simpa using hz i

/-- Pullback of unrestricted families. -/
def raw : P.Family →ₗ[ℂ] Q.Family where
  toFun f j w := f (A.index j) (A.arg j w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Control of every seminorm without a change of exponential type or degree. -/
def ActsOnStage (r : Radius) : Prop :=
  ∃ L : P.Stage r →L[ℂ] Q.Stage r, ∀ f,
    Q.readStage r (L f) = A.raw (P.readStage r f) ∧
    ∀ N, Q.seminorms r Set.univ N (L f) ≤
      (1 + (A.bound : ℝ)) ^ N * P.seminorms r Set.univ N f

end AffineChange

/-- A bijective reindexing gives a homeomorphism of Paley–Wiener spaces.
The inverse satisfies the same bound. -/
def PaleyWienerTranslationStatement : Prop :=
  ∀ {I J : Type*} (P : Data I) (Q : Data J) (A : AffineChange P Q),
    Function.Bijective A.index →
    ∃ B : AffineChange Q P, B.bound = A.bound ∧
      Function.LeftInverse B.raw A.raw ∧ Function.RightInverse B.raw A.raw ∧
      (∀ r, A.ActsOnStage r ∧ B.ActsOnStage r) ∧
      ∃ e : P.Space ≃L[ℂ] Q.Space, (∀ f, Q.read (e f) = A.raw (P.read f)) ∧
        (∀ g, P.read (e.symm g) = B.raw (Q.read g))

end Langlands.Endoscopy.Archimedean.PW
