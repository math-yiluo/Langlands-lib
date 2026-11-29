import Langlands.Global.Factors.CuspidalPairEisensteinSeries
import Langlands.Representation.Shahidi.Geometry
import Langlands.Representation.Archimedean.GeneralLinear
import Langlands.Global.RankinSelberg.RealLocalWhittakerModel
import Langlands.Global.RankinSelberg.ComplexPlaceFunctionalEquationReduction
import Mathlib.Analysis.Meromorphic.Basic

/-! # The local two-block Jacquet integral at a real or complex place

For `K = ℝ` or `ℂ`, `N = r + t + 2` and the standard upper parabolic `P = MU` of `GL_N(K)` with
blocks of sizes `r + 1` and `t + 1`, this module defines the scalar Jacquet integrand of a
smooth `K`-finite section of normalized induction, with Shahidi's height, block Weyl
representative and exchanged radical, and states the regular continuation and nonvanishing of
the Jacquet integral when the inducing spaces are the exact Whittaker models of two standard
modules. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.Global

open MeasureTheory LocalFactor.Archimedean

namespace CuspidalPairEisenstein.LocalJacquet

variable (K : Type) [RCLike K] (r t : ℕ)

/-- The normalized absolute value `|x|_K = ‖x‖ ^ [K : ℝ]`: the usual absolute value on `ℝ` and
its square on `ℂ`. -/
def normalizedAbs (x : K) : ℝ := ‖x‖ ^ Module.finrank ℝ K

/-- The modulus `δ_P(m) = |det m₁|_K^(t+1) |det m₂|_K^(-(r+1))` of `P` on the Levi element
`m = diag(m₁, m₂)`. -/
def leviModulus (m : (blockShape r t).Levi K) : ℝ :=
  normalizedAbs K (m (0 : Fin 2)).val.det ^ (t + 1) /
    normalizedAbs K (m (1 : Fin 2)).val.det ^ (r + 1)

open Classical in
/-- Shahidi's power `H(g)^s`: for a factorization `g = p k` with `p ∈ P(K)` and `k` unitary, it is
`exp((s / N) log δ_P(p))`, where `δ_P(p)` is the modulus of the Levi component of `p`. -/
def heightPower (s : ℂ) (g : GeneralLinear (r + t + 2) K) : ℂ :=
  if h : ∃ p : (blockShape r t).parabolic K, ∃ k ∈ Archimedean.unitaryCompact K (r + t + 2),
      p.val * k = g then
    Complex.exp (s / ((r + t + 2 : ℕ) : ℂ) *
      (Real.log (leviModulus K r t ((blockShape r t).leviProjection K h.choose)) : ℂ))
  else 1

/-- Shahidi's block Weyl representative `w = [[0, I_(r+1)], [I_(t+1), 0]]` in `GL_N(K)`. -/
def openCellWeyl : GeneralLinear (r + t + 2) K :=
  GeneralLinear.reindex (finCongr (by omega : r + 1 + (t + 1) = r + t + 2))
    (Shahidi.blockWeyl (r + 1) (t + 1) K)

/-- The element `u'(X) = [[I_(t+1), X], [0, I_(r+1)]]` of the upper unipotent radical of the
parabolic with exchanged block sizes `(t + 1, r + 1)`, for `X ∈ M_((t+1)×(r+1))(K)`. -/
def openCellUnipotent (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) :
    GeneralLinear (r + t + 2) K :=
  GeneralLinear.reindex (finCongr (by omega : r + 1 + (t + 1) = r + t + 2))
    (Shahidi.intertwiningUnipotent (r + 1) (t + 1) K X)

/-- A Haar measure on the additive group `M_((t+1)×(r+1))(K)`, for its Borel σ-algebra (which is
not made an instance). -/
def openCellHaar :
    @Measure (Matrix (Fin (t + 1)) (Fin (r + 1)) K)
      (borel (Matrix (Fin (t + 1)) (Fin (r + 1)) K)) :=
  letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) K) := borel _
  haveI : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) K) := ⟨rfl⟩
  haveI : LocallyCompactSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → K))
  Measure.addHaar

/-- The normalized slice `m ↦ δ_P(m)^(-1/2) f(m k)` of a function `f` on `GL_N(K)` at `k`. -/
def normalizedSlice (f : GeneralLinear (r + t + 2) K → ℂ) (k : GeneralLinear (r + t + 2) K)
    (m : (blockShape r t).Levi K) : ℂ :=
  ((Real.sqrt (leviModulus K r t m))⁻¹ : ℝ) * f ((blockShape r t).leviEmbedding K m * k)

/-- The span of the functions `(m₁, m₂) ↦ W₁(m₁) W₂(m₂)` on the Levi, for `W₁ ∈ W₁` and
`W₂ ∈ W₂`. -/
def leviProductSpan (W₁ : Submodule ℂ (GeneralLinear (r + 1) K → ℂ))
    (W₂ : Submodule ℂ (GeneralLinear (t + 1) K → ℂ)) :
    Submodule ℂ ((blockShape r t).Levi K → ℂ) :=
  Submodule.span ℂ (Set.range fun w : W₁ × W₂ => fun m : (blockShape r t).Levi K =>
    w.1.val (m (0 : Fin 2)) * w.2.val (m (1 : Fin 2)))

/-- Scalar form of a smooth `K`-finite section of normalized induction from `W`: `f` is smooth,
left invariant under the unipotent radical `U(K)`, its normalized slices at unitary `k` lie in
`W`, and its right translates by the unitary group span a finite-dimensional space. -/
def IsInducedSection (W : Submodule ℂ ((blockShape r t).Levi K → ℂ))
    (f : GeneralLinear (r + t + 2) K → ℂ) : Prop :=
  ContMDiff (Archimedean.matrixModel K (r + t + 2)) 𝓘(ℝ, ℂ) ∞ f ∧
  (∀ v ∈ (blockShape r t).unipotentSubgroup K, ∀ g : GeneralLinear (r + t + 2) K,
    f (v * g) = f g) ∧
  (∀ k ∈ Archimedean.unitaryCompact K (r + t + 2), normalizedSlice K r t f k ∈ W) ∧
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range
    (fun k : Archimedean.unitaryCompact K (r + t + 2) =>
      fun g : GeneralLinear (r + t + 2) K => f (g * k.val))))

/-- The Jacquet integrand `f(w u'(X)) H(w u'(X))^s conj(ψ(u'(X)))`, where `ψ` is evaluated at the
sum of the superdiagonal entries of `u'(X)`. -/
def jacquetIntegrand (ψ : K → ℂ) (f : GeneralLinear (r + t + 2) K → ℂ) (s : ℂ)
    (X : Matrix (Fin (t + 1)) (Fin (r + 1)) K) : ℂ :=
  let v := openCellUnipotent K r t X
  let g := openCellWeyl K r t * v
  f g * heightPower K r t s g *
    starRingEnd ℂ (ψ (∑ i : Fin (r + t + 1),
      (v : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) K) i.castSucc i.succ))

/-- At `s₀` there is a smooth `K`-finite section induced from `W` whose Jacquet integrand is
integrable on a right half-plane, with integral equal there to a meromorphic function on `ℂ`
analytic and nonzero at `s₀`. -/
def HasRegularJacquetIntegral (ψ : K → ℂ) (W : Submodule ℂ ((blockShape r t).Levi K → ℂ))
    (s₀ : ℂ) : Prop :=
  ∃ f : GeneralLinear (r + t + 2) K → ℂ, IsInducedSection K r t W f ∧
    ∃ c : ℂ → ℂ, MeromorphicOn c Set.univ ∧ AnalyticAt ℂ c s₀ ∧ c s₀ ≠ 0 ∧
      ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
        (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) K) := borel _;
          Integrable (jacquetIntegrand K r t ψ f s) (openCellHaar K r t)) ∧
        c s = (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) K) := borel _;
          ∫ X, jacquetIntegrand K r t ψ f s X ∂(openCellHaar K r t))

end CuspidalPairEisenstein.LocalJacquet

open CuspidalPairEisenstein.LocalJacquet RankinSelbergGlobal

/-- For real block lists `d₁`, `d₂` of ranks `r + 1` and `t + 1`, a nonzero real additive
parameter `a` and any `s₀ ∈ ℂ`, the Jacquet integral of `GL_(r+t+2)(ℝ)` for the character
`ψ_a` has a section induced from the exact Whittaker models of the standard modules of `d₁` and
`d₂` for `ψ_a`, convergent on a right half-plane and equal there to a meromorphic function
analytic and nonzero at `s₀`. -/
def ArchimedeanTwoBlockJacquetRealStatement : Prop :=
  ∀ (r t : ℕ) (d₁ d₂ : List RealBlock), realRank d₁ = r + 1 → realRank d₂ = t + 1 →
  ∀ (a : ℝˣ) (s₀ : ℂ),
    HasRegularJacquetIntegral ℝ r t (fun x => (realScaledCharacter a).complex x)
      (leviProductSpan ℝ r t (realWhittakerModel r d₁ a) (realWhittakerModel t d₂ a)) s₀

/-- For lists `d₁`, `d₂` of `r + 1` and `t + 1` complex characters, a nonzero complex additive
parameter `a` and any `s₀ ∈ ℂ`, the Jacquet integral of `GL_(r+t+2)(ℂ)` for the character
`ψ_a` has a section induced from the exact Whittaker models of the standard modules of `d₁` and
`d₂` for `ψ_a`, convergent on a right half-plane and equal there to a meromorphic function
analytic and nonzero at `s₀`. -/
def ArchimedeanTwoBlockJacquetComplexStatement : Prop :=
  ∀ (r t : ℕ) (d₁ d₂ : List ComplexCharacterData), d₁.length = r + 1 → d₂.length = t + 1 →
  ∀ (a : ℂˣ) (s₀ : ℂ),
    HasRegularJacquetIntegral ℂ r t (fun x => (complexScaledCharacter a).complex x)
      (leviProductSpan ℂ r t (complexWhittakerModel r d₁ a) (complexWhittakerModel t d₂ a)) s₀

/-- The real and the complex local two-block Jacquet statements together: the archimedean
local input of `CuspidalPairEisensteinArchimedeanJacquetStatement`. -/
def ArchimedeanTwoBlockJacquetStatement : Prop :=
  ArchimedeanTwoBlockJacquetRealStatement ∧ ArchimedeanTwoBlockJacquetComplexStatement

end Langlands.Global
