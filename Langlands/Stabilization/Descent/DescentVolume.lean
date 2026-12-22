import Langlands.Stabilization.Descent.DescentAlignment
import Langlands.LinearAlgebra.GMFamilyDescentVolume

/-! # The real determinant in the regular auxiliary sum -/

noncomputable section

namespace Langlands.Stabilization.Descent

open GMFamily

/-- Gram volume of the images under the transpose of `descentPair` of the two
orthonormal bases of the target summands. On the isomorphism locus this is `d(D)`
for the orthogonal quotient measures of MW VI.6.10. -/
def descentPairVolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (G A M R L : Submodule ℝ E) : ℝ :=
  let b := stdOrthonormalBasis ℝ (M ⊓ Rᗮ : Submodule ℝ E)
  let c := stdOrthonormalBasis ℝ (Lᗮ : Submodule ℝ E)
  gramVolume (fun i => (A ⊓ Gᗮ : Submodule ℝ E).orthogonalProjectionOnto
    (Sum.elim (fun j => (b j : E)) (fun k => (c k : E)) i))

/-- MW VI.6.10 (10) with the local coefficient taken on the orthogonal sum of
all places and the global components already embedded diagonally. -/
def DescentVolumeStatement : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (G A M R L : Submodule ℝ E), A ≤ M → R ≤ M →
    A ⊓ (R ⊓ L) = G → A ⊔ (R ⊓ L) = M → R ⊔ L = ⊤ →
    descentPairVolume G A M R L = dDescent A G M (R ⊓ L) * dDescent R (R ⊓ L) ⊤ L ∧
    descentPairVolume G A M R L ≠ 0

end Langlands.Stabilization.Descent
