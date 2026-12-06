import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesDistributionQuotient
import Langlands.Group.GL.SingletonBlocks

/-!
# Parabolic induction of distributional quotients

For `F = ℝ` or `ℂ`, a block shape `B` of `N` and, for every block `i`, data `(D_i, c_i, ν_i)` of a
finite-order distribution on `K_{N_i} = O(N_i)` or `U(N_i)` (words of skew-Hermitian directions,
coefficients and finite measures), this module defines the Levi product transform
`f ↦ (g ↦ Λ(R(g) f))` on functions on `GL_N(F)`, where `Λ` is the tensor product of the
distributions of the blocks, carried to the Levi `K_{N_1} × ⋯ × K_{N_m}` of `K_N`. It states
that if each block transform maps the `K`-finite principal series of continuous characters
`χ_i` into and onto the `K`-finite functions of a block `π_i`, then for every `s` the Levi
product transform maps the `K`-finite functions of the induced representation of the
characters `χ_i` from the upper triangular Borel subgroup into and onto those of `I(π, s)`, and
commutes with right derivatives. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

-- As in `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`: the charts on
-- units need reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F] {N : ℕ}

/-- The matrix of `𝔤𝔩_N(F)` whose diagonal block `i` of `B` is `X`, all other entries being
zero. -/
def blockLieEmbedding (B : BlockShape N) (i : Fin B.length)
    (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) : Matrix (Fin N) (Fin N) F :=
  Matrix.reindex B.indexEquiv B.indexEquiv
    (Matrix.blockDiagonal' (Pi.single (M := fun i => Matrix (Fin (B.size i)) (Fin (B.size i)) F)
      i X))

/-- The word in `𝔤𝔩_N(F)` obtained by concatenating, in the order of the blocks, the words
`D i` of the blocks, each embedded by `blockLieEmbedding`. -/
def leviWord (B : BlockShape N)
    (D : ∀ i : Fin B.length, List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)) :
    List (Matrix (Fin N) (Fin N) F) :=
  (List.finRange B.length).flatMap fun i => (D i).map (blockLieEmbedding B i)

/-- The Levi product transform
`f ↦ (g ↦ ∑_j (∏_i c_i(j_i)) ∫_{K_M} (R(D_j) R(g) f)(k) d(⊗_i ν_i(j_i))(k))`, with `j` running
over the families of indices of the blocks, `D_j` the concatenation of the words `D_i(j_i)`
embedded in the diagonal blocks, and `k = (k_i)` in `K_M = ∏_i K_{N_i}` embedded block
diagonally in `GL_N(F)`. -/
def leviDistributionTransform (B : BlockShape N) [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)]
    {r : Fin B.length → ℕ}
    (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
    (f : Langlands.GeneralLinear N F → ℂ) : Langlands.GeneralLinear N F → ℂ :=
  fun g => ∑ j : (∀ i, Fin (r i)), (∏ i, c i (j i)) *
    ∫ k, iteratedRightDerivative F (leviWord B fun i => D i (j i))
        (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) g f)
        (B.leviEmbedding F fun i => (k i : Langlands.GeneralLinear (B.size i) F))
      ∂(Measure.pi fun i => ν i (j i))

/-- Parabolic induction of distributional quotients over `F`: let `π` be blocks of a shape `B`
of `N`, let every `χ_i(a)` be a continuous character of `Fˣ` (continuous, multiplicative, with
`χ_i(a)(1) = 1`), and suppose that for every block `i` the transform `distributionTransform F
(D i) (c i) (ν i)` (finite measures, skew-Hermitian letters) maps the `K`-finite functions of
`principalSeries F (B.size i) (χ i)` into and onto the `K`-finite functions of `π i`. Let `π̃` be
blocks of the shape of `N` blocks of size one whose block at the coordinate of position `a` of
block `i` is spanned by `g ↦ χ_i(a)(det g)`. Then for every `s`, with `s̃` the parameter
`s̃_p = s_i` for the coordinates `p` of block `i`, `leviDistributionTransform B D c ν` maps
`I(π̃, s̃)_K` into `I(π, s)_K`, commutes there with every right derivative `R(X)`, and maps
`I(π̃, s̃)_K` onto `I(π, s)_K`. -/
def InducedDistributionQuotientFor (F : Type) [RCLike F] : Prop :=
  letI : ∀ n : ℕ, MeasurableSpace (unitaryCompact F n) := fun _ => borel _
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks F B) (χ : Fin B.length → ℕ → Fˣ → ℂ)
    (r : Fin B.length → ℕ) (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
    (πt : Blocks F (singletons N)),
    (∀ i a, Continuous (χ i a) ∧ χ i a 1 = 1 ∧ ∀ x y, χ i a (x * y) = χ i a x * χ i a y) →
    (∀ i j, IsFiniteMeasure (ν i j)) →
    (∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X) →
    (∀ i, ∀ f ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f ∈ (π i).KFinite) →
    (∀ i, ∀ f ∈ (π i).KFinite, ∃ f' ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f' = f) →
    (∀ p : Fin N, (πt p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 F =>
        χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g)}) →
    ∀ s : Fin B.length → ℂ,
      (∀ f ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)),
        leviDistributionTransform B D c ν f ∈ inducedKFinite π s ∧
          ∀ X : Matrix (Fin N) (Fin N) F,
            rightDerivative (matrixModel F N) X (leviDistributionTransform B D c ν f) =
              leviDistributionTransform B D c ν (rightDerivative (matrixModel F N) X f)) ∧
      ∀ f ∈ inducedKFinite π s, ∃ f' ∈ inducedKFinite πt (fun p => s (B.coordinateBlock p)),
        leviDistributionTransform B D c ν f' = f

/-- Parabolic induction of distributional quotients over `ℝ` and over `ℂ`. -/
def InducedDistributionQuotient : Prop :=
  InducedDistributionQuotientFor ℝ ∧ InducedDistributionQuotientFor ℂ

end Langlands.NormalizedIntertwining.Archimedean
