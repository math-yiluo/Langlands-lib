import Langlands.Endoscopy.CoTempered.JacquetExpansion
import Langlands.Endoscopy.CoTempered.MixedGamma

/-! # Realizing the gamma expansion of case (c) from tensor presentations

In case (c) of Lemma 7.2.3 the smaller A-parameter `ψ₀'` of §7.6 contains the mixed
block `ρ₁ ⊠ S₂ ⊠ S_(d-1)`. Its associated L-parameter consists of twisted blocks of
Deligne length two, so the presentation of `ψ₀'` is given on an explicit multiset of
twisted blocks rather than through `JacquetGamma.Family`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w

namespace MixedGamma
variable {W : Type w}

/-- The associated L-parameter of the mixed block `a ⊠ S₂ ⊠ S_l` (Deligne length two,
Arthur length `l`): the `l` blocks `a |·|^((l-1-2i)/2) ⊠ S₂`, with the doubled twists in
descending order as in `initialStrings`. -/
def mixedStrings (a : W) (l : ℕ) : Multiset (W × ℤ × ℕ) :=
  (Finset.univ : Finset (Fin l)).val.map fun i : Fin l => (a, (l : ℤ) - 1 - 2 * (i : ℕ), 2)

variable [DecidableEq W]

/-- The tempered blocks of `σ₀'` in case (c): `m - 1` blocks `ρ₁ ⊠ S_d` and the block
`ρ₁ ⊠ S_t` are removed and `m - 2` blocks `ρ₁ ⊠ S_(d-2)` are added. At `d = 2` the
added blocks have length zero and contribute nothing to `initialStrings`. -/
def base {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) : Multiset (W × ℕ) :=
  φ - JacquetBlocks.removedA C.ρ C.d C.t C.m + Multiset.replicate (C.m - 2) (C.ρ, C.d - 2)

/-- Ordinary parameter change in case (c): `m - 2` pairs of singles at doubled centers
`±(d-1)` and one pair of Deligne length `k+1` at doubled centers `±(d-1+k)`,
`k = (t-d)/2`. -/
def extendC {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p)
    (Δ : Multiset (W × ℤ × ℕ)) : Multiset (W × ℤ × ℕ) :=
  let k := (C.t - C.d)/2
  Δ + (C.m - 2) • JacquetGamma.twists C.ρ ((C.d : ℤ)-1) 1 +
    JacquetGamma.twists C.ρ ((C.d : ℤ)-1+k) (k+1)

/-- Tensor presentations of the factors of case (c), in the fixed Weil bases of the
presentation `source` of the original data. The smaller data `D'` shares the field, the
GL block, the additive character and the measure with `X.D`; only `ψ₀` and `φ_{π₀}`
change. `A` is the mixed block on the hatted side, `ρ₁ ⊠ S_(d-1) ⊠ S₂`. -/
structure Models (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀)
    (D' : StarData.{u,g,r,i,o}) where
  /-- The ordinary blocks of `φ_{π₀'}`. -/
  Δ : Multiset (W × ℤ × ℕ)
  /-- Presentations of the GL block, of `ψ₀` and of `φ_{π₀}`. -/
  source : JacquetGamma.Family X.D.factors X.φ₀ (extendC C Δ)
  /-- The assumptions of the Weil spectrum computation on the line `ρ₁`. -/
  line : JacquetGamma.Line source X.block C.ρ
  n' : ℕ
  ψ₀' : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  φπ₀' : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n'
  /-- Only `ψ₀` and `φ_{π₀}` change. -/
  factors : D'.factors = { X.D.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }
  /-- The infinitesimal parameters of `ψ₀'` and `φ_{π₀'}` are conjugate. -/
  infinitesimal : JacquetGamma.Infinitesimal D'.factors
  /-- `ψ₀'` is the dual of the tempered blocks `base C` plus the mixed block
  `ρ₁ ⊠ S₂ ⊠ S_(d-1)`. -/
  arthur : InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep ψ₀') source.ρ
    (initialStrings (base C) + mixedStrings C.ρ (C.d - 1))
  /-- `φ_{π₀'}` on the ordinary blocks `Δ`. -/
  standard : InitialFamilyShape X.D.factors.F X.D.factors.E φπ₀' source.ρ Δ
  k : ℕ
  /-- The mixed block on the hatted side. -/
  A : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) k
  /-- The diagonal restriction of `A` is `ρ₁ ⊠ S₁ ⊠ (S_d ⊕ S_(d-2))`. -/
  diagonal : InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep (diagonalA A))
    source.ρ (initialStrings ({(C.ρ, C.d)} + {(C.ρ, C.d - 2)}))
  /-- The swap of `A` is the mixed block `ρ₁ ⊠ S₂ ⊠ S_(d-1)`. -/
  swap : InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep (swapRep A))
    source.ρ (mixedStrings C.ρ (C.d - 1))

end MixedGamma

/-- Produce the multiplicative expansions of case (c) from the tensor presentations.
The mixed block of the expansion is the one of the presentations. -/
def MixedExpansionStatement : Prop :=
  InitialTensorStatement.{u,u,w} → WeilSpectrumStatement.{u,u} → JacquetBlockStatement →
  SegmentZetaStatement → ∀ {W : Type w} [DecidableEq W]
    (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀) (D' : StarData.{u,g,r,i,o}),
    C.CaseC → ∀ M : MixedGamma.Models X C D',
    ∃ H : MixedGamma.Expansion X C D', H.k = M.k ∧ HEq H.A M.A

end Langlands.Endoscopy.CoTempered
