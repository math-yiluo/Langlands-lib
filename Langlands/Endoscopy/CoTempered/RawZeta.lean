import Langlands.Endoscopy.CoTempered.InitialZeta

/-! # The segment quotient before reflection of the GL weights -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Filter
open scoped Topology

/-- Spectral contribution of the string of length `d` centered at `a/2` divided by
its single Deligne block, before reindexing the denominator across the GL weights. -/
def rawZetaTerm (q : ℝ) (z : ℂ) (a : ℤ) (d : ℕ) (s : ℂ) : ℂ :=
  let R := (Real.sqrt q : ℂ)
  let A := R ^ a
  let B := R ^ (d - 1)
  let T := Complex.exp (-s * Real.log q)
  (-A / (R * z * T)) ^ (d - 1) * (1 - z * T * (B / A)) / (1 - z * T / (A * B))

/-- The nonvanishing, replacement and reflection identities needed in §7.3. -/
def RawZetaStatement : Prop :=
  ∀ q : ℝ, 1 < q →
    (∀ (z : ℂ) (a : ℤ) (d : ℕ), z ≠ 0 →
      ∀ᶠ s : ℂ in 𝓝[≠] 0, rawZetaTerm q z a d s ≠ 0) ∧
    (∀ (z : ℂ) (a : ℤ) (y : ℕ) (s : ℂ),
      rawZetaTerm q z a 1 s * rawZetaTerm q z a (2*y+1) s =
        rawZetaTerm q z (a + y) (y+1) s * rawZetaTerm q z (a - y) (y+1) s) ∧
    (∀ (X : Multiset ℂ) (n d : ℕ) (s : ℂ),
      (∏ i ∈ Finset.range n,
        (X.map fun z => rawZetaTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d s).prod) =
        zetaBlock q X n d s)

end Langlands.Endoscopy.CoTempered
