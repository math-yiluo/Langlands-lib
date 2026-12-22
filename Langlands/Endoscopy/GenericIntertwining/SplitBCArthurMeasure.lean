import Langlands.Endoscopy.GenericIntertwining.ArthurMeasure
import Langlands.Endoscopy.GenericIntertwining.UnramifiedProducts
import Langlands.Endoscopy.GenericIntertwining.BlockValuation
import Langlands.LocalFactor.Abelian.Padic

/-! # Arthur's measures on the same-Levi quotients of `Sp_{2n}` and `SO_{2n+1}`

For the split symplectic and odd orthogonal matrix models `SplitBC.points b n F`: the
Chevalley root vectors `X_α` of the splitting of `SplitBC.rootVector` (one for each root of
the diagonal torus), and Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}`, the measure
`arthurMeasure` of these root vectors: the image under `t ↦ exp (∑ t_α X_α)`, over the roots
`α` of `N_{Q'}` that are not roots of `N_Q`, of the product of copies of a Haar measure on
`F` (Arthur 2013, §2.3, p. 82; AGIKMS, §1.2, p. 17).
-/

noncomputable section

open MeasureTheory Matrix
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

namespace SplitBCArthurMeasure

open SplitBC

universe u

variable (b : Family) (n : ℕ) (K : Type u) [Field K]

/-- The projection `A ↦ A - J⁻¹ Aᵀ J` (with `J = gram b n K`, `J⁻¹ = ± Jᵀ`) onto the Lie
algebra of the isometry group of `J`: `skew (E_{ij}) = E_{ij} - ε_i ε_j E_{j'i'}`, where
`i' = rev i` and `ε_i = J_{i i'}`. -/
def skew (A : Mat b n K) : Mat b n K :=
  A - (gram b n K)ᵀ * Aᵀ * gram b n K

/-- The exponent of `2` in the `i`-th coordinate of the Chevalley lattice: the lattice is
`O^{2n}` for `Sp_{2n}` and `O^n ⊕ O ⊕ 2 O^n` for `SO_{2n+1}` (coordinates after the middle one
divisible by `2`). -/
def latticeExp (k : Index b n) : ℤ := if b = .oddSO ∧ n < k.val then 1 else 0

/-- The factor with `X_{(i,j)} = scale i j • skew (E_{ij})`: `1/2` on the antidiagonal of
`Sp_{2n}` (where `skew (E_{i i'}) = 2 E_{i i'}`), and otherwise the power of `2` that makes
`X_{(i,j)}` a generator of the root space in the endomorphisms of the lattice of
`latticeExp`. -/
def scale (i j : Index b n) : K :=
  if b = .sp ∧ j = i.rev then (2 : K)⁻¹
  else (2 : K) ^ max (latticeExp b n i - latticeExp b n j)
    (latticeExp b n j.rev - latticeExp b n i.rev)

/-- The root vector at the position `q = (i, j)`. At the simple positions `(i, i + 1)` it is
the root vector `SplitBC.rootVector` of the splitting, and the family of all of them is a
Chevalley basis of the root spaces (Steinberg's normalization: `[X_α, X_{-α}]` is the coroot
of `α`); for instance `X_{-e_n} = 2 (E_{n+1,n} - E_{n+2,n+1})` and
`X_{e_i + e_j} = (E_{i j'} - E_{j i'}) / 2` for `SO_{2n+1}` (positions from `1`). -/
def rootVector (q : Index b n × Index b n) : Mat b n K :=
  scale b n K q.1 q.2 • skew b n K (Matrix.single q.1 q.2 1)

/-- One position for each root of the diagonal torus: the off-diagonal positions `(i, j)`
with `i + j + 1 ≤ size b n`, the antidiagonal (`i + j + 1 = size b n`) omitted for
`SO_{2n+1}`, where `skew` vanishes on it. The positions `(i, j)` and `(j', i')` give the same
root space, and exactly one of them is kept. -/
def roots : Finset (Index b n × Index b n) :=
  Finset.univ.filter fun q => q.1 ≠ q.2 ∧ q.1.val + q.2.val + 1 ≤ size b n ∧
    ¬ (b = .oddSO ∧ q.1.val + q.2.val + 1 = size b n)

end SplitBCArthurMeasure

open SplitBCArthurMeasure LocalFactor.PadicAbelian in
/-- Arthur's measure on `(N_Q ∩ N_{Q'}) \ N_{Q'}` for `SplitBC.points b n F`, Borel for the
quotient topology: `arthurMeasure` of the root vectors `rootVector b n F q`, `q ∈ roots b n`,
with all factors `1`, that is, the image of the product of copies of the measure `μF` on
`F`, one for each root `α` of `N_{Q'}` that is not a root of `N_Q`, under
`t ↦ (N_Q ∩ N_{Q'}) exp (∑_α t_α X_α)`. For `Q, Q'` with Levi factor `M` in the set of conjugates of the standard parabolics, this is
the measure of Arthur (2013), §2.3, p. 82, defined by the Chevalley basis of the splitting
and the measure on `F` that is self-dual with respect to `ψ`. -/
def splitBCArthurMeasure {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family)
    (n : ℕ) {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    {M : Subgroup (SplitBC.points b n F.Carrier)} (Q Q' : LeviParabolic M) :
    @Measure (WeylQuotient Q.N Q'.N 1) (borel _) :=
  arthurMeasure μF.val.measure (fun q : roots b n => rootVector b n F.Carrier q.val) 1 Q Q'

end Langlands.Endoscopy.GenericIntertwining
