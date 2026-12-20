import Langlands.Endoscopy.CoTempered.RawZeta
import Langlands.Endoscopy.Parameter.BlockGamma

/-! # Comparing a string of twists with a Deligne block -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Filter
open scoped _root_.Topology

/-- The contribution of one Frobenius eigenvalue, with doubled center `a` and
length `d`, for the string of twists and for the single Deligne block. -/
def SegmentZetaStatement : Prop :=
  ∀ (q : ℝ) (z : ℂ) (a : ℤ) (d : ℕ), 1 < q → z ≠ 0 → 0 < d →
    let R := (Real.sqrt q : ℂ)
    ∀ᶠ s : ℂ in 𝓝[≠] 0,
      blockTerm q (z * R ^ (-a)) d s ≠ 0 ∧
      (∏ i ∈ Finset.range d, blockTerm q
        (z * R ^ (-(a + (2 * (i : ℤ) + 1 - (d : ℤ))))) 1 s) /
          blockTerm q (z * R ^ (-a)) d s = rawZetaTerm q z a d s

end Langlands.Endoscopy.CoTempered
