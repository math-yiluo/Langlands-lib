import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.Archimedean.ComplexGenericParameterReduction
import Langlands.Representation.Archimedean.RealGenericUnitaryInducingData
import Langlands.LocalFactor.ArchimedeanPairFactor
import Langlands.Representation.Archimedean.UnitaryGenericPairRegularityStatement
import Langlands.Global.RankinSelberg.RealLocalWhittakerModel
import Langlands.Global.RankinSelberg.ArchimedeanIntegrals

/-!
# The Rankin–Selberg normalizing factor of the intertwining operators of `GL_N(ℝ)` and `GL_N(ℂ)`

Mœglin–Waldspurger (1989), §I.1, p. 607, normalize `M(σ, π, s)` by
`r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j) /
(L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))`, where at an archimedean place the
factors are those of the Langlands parameters. A `ParameterSystem F` bundles the archimedean
Langlands data used here: the blocks of Langlands parameters, their contragredients, the pair
`L`- and `ε`-factors, the Haar measure self-dual for `ψ_a`, the relation between a block and
its Langlands parameter, and MW's discrete series with their parameters `t` (§I.3). The
Library's real and complex data give `realParameterSystem` and `complexParameterSystem`. See
the paired Markdown.
-/

noncomputable section

open scoped TensorProduct Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.LocalFactor Langlands.LocalFactor.Archimedean
  Langlands.HarmonicAnalysis Langlands.Archimedean

/-! ### Parameter systems -/

/-- Archimedean Langlands data for `GL_n(F)`, `F = ℝ` or `ℂ`: a type `Param` of blocks of
Langlands parameters (irreducible representations of the Weil group of `F`, up to a choice of
presentation), with

* `dual`, the contragredient of a block;
* `exponentRe`, the real part of the exponent `t` by which `|·|^t` enters the block;
* `IsParameter b ds`, the relation "the list `ds` is a Langlands parameter of the block `b`";
* `pairL xs ys`, the `L`-factor `L(s, φ ⊗ φ')` of the sum `φ` of the blocks `xs` tensored
  with the sum `φ'` of the blocks `ys`, as the reciprocal of an entire function;
* `pairEpsilon xs ys a s`, the factor `ε(s, φ ⊗ φ', ψ_a)` for the additive character `ψ_a`
  of `F` indexed by `a ∈ Fˣ`, with the Haar measure self-dual for `ψ_a`;
* `selfDualMeasure a`, the Haar measure on `F` self-dual for `ψ_a`;
* `IsDiscrete x`, the block is the parameter of one of MW's discrete series (§I.3);
* `discreteParameter x`, MW's parameter `t` of that discrete series (§I.3, pp. 610–611);
* `IsGeneric b`, the `(𝔤, K)`-module of the block `b` is generic (has a nonzero Whittaker
  functional);
* `IsUnitarizable b`, the `(𝔤, K)`-module of the block `b` is unitarizable. -/
structure ParameterSystem (F : Type) [RCLike F] [MeasurableSpace F] where
  /-- Blocks of Langlands parameters. -/
  Param : Type
  /-- The contragredient of a block. -/
  dual : Param → Param
  /-- The real part of the exponent of a block. -/
  exponentRe : Param → ℝ
  /-- `ds` is a Langlands parameter of the block `b`. -/
  IsParameter : ∀ {n : ℕ}, Block F n → List Param → Prop
  /-- The pair `L`-factor of two lists of blocks. -/
  pairL : List Param → List Param → ReciprocalEntire
  /-- The pair `ε`-factor of two lists of blocks for `ψ_a` and the self-dual measure. -/
  pairEpsilon : List Param → List Param → Fˣ → ℂ → ℂˣ
  /-- The Haar measure on `F` self-dual for `ψ_a`. -/
  selfDualMeasure : Fˣ → AdditiveHaarMeasure F
  /-- The block is the parameter of a discrete series in MW's sense. -/
  IsDiscrete : Param → Prop
  /-- MW's parameter `t` of the discrete series with this parameter. -/
  discreteParameter : Param → ℝ
  /-- The `(𝔤, K)`-module of the block is generic. -/
  IsGeneric : ∀ {n : ℕ}, Block F n → Prop
  /-- The `(𝔤, K)`-module of the block is unitarizable. -/
  IsUnitarizable : ∀ {n : ℕ}, Block F n → Prop

/-! ### The real system -/

/-- `ds` is a Langlands parameter of the block `b` of `GL_n(ℝ)`: the real blocks `ds` have
total rank `n` and are in Langlands order, every induced block has positive weight, and the
standard module of `ds` maps nonzero to the `(𝔤, K)`-module of `b`. Apart from the positive
weights this is the relation of the Library's `RealLanglandsQuotientStatement`: for
irreducible `b` the map is onto, so `b` is the Langlands quotient of the standard module of
`ds`. The positive weights make the blocks the essentially discrete series of `GL_1(ℝ)` and
`GL_2(ℝ)` in a unique way, so that `ds` is unique up to order. -/
def IsRealLanglandsParameter {n : ℕ} (b : Block ℝ n) (ds : List RealBlock) : Prop :=
  realRank ds = n ∧ Langlands.Archimedean.IsRealLanglandsOrdered ds ∧
    (∀ d : ComplexCharacterData, RealBlock.induced d ∈ ds → 0 < d.weight) ∧
    ∃ B : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) →ₗ[ℂ] b.KFinite,
      B ≠ 0 ∧ IsRealStandardIntertwiner n b.gkRep b.gkLie ds B

/-- MW's parameter `t` of a discrete series of `GL_1(ℝ)` or `GL_2(ℝ)` with real parameter
block `x` (§I.3, pp. 610–611): `0` for a unitary character of `ℝ^×`, and `m / 2`, half the
Harish-Chandra parameter `m`, for the discrete series induced from
`(z / |z|)^m |z|^{2 i α}`, `m > 0`. -/
def realDiscreteParameter : RealBlock → ℝ
  | .character _ => 0
  | .induced d => (d.weight : ℝ) / 2

/-- The archimedean Langlands data of `GL_n(ℝ)`: real blocks (characters of `ℝ^×` and
inductions of characters of `ℂ^×`), their contragredients `RealLocalJacquet.dualBlock`, the
Library's pair factors `realPairLFactor` and `realPairEpsilon` for `ψ_a = realScaledCharacter a`
and the measure `realSelfDualMeasure a = |a|^{1/2} dx`, the discrete blocks
`IsRealUnitaryDiscreteBlock`, genericity `IsRealGenericGKModule` and unitarizability
`IsRealUnitarizableGKModule`. -/
def realParameterSystem : ParameterSystem ℝ where
  Param := RealBlock
  dual := Langlands.Global.RankinSelbergGlobal.RealLocalJacquet.dualBlock
  exponentRe := realBlockExponent
  IsParameter b ds := IsRealLanglandsParameter b ds
  pairL := realPairLFactor
  pairEpsilon xs ys a s :=
    realPairEpsilon xs ys a (NNReal.sqrt ‖(a : ℝ)‖₊)
      (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)) s
  selfDualMeasure := Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal.realSelfDualMeasure
  IsDiscrete := IsRealUnitaryDiscreteBlock
  discreteParameter := realDiscreteParameter
  IsGeneric {n} b := IsRealGenericGKModule n b.gkLie
  IsUnitarizable {n} b := IsRealUnitarizableGKModule n b.gkRep b.gkLie

/-! ### The complex system -/

/-- `ds` is a Langlands parameter of the block `b` of `GL_n(ℂ)`: there are `n` complex
characters `ds`, in Langlands order, and the standard module of `ds` maps nonzero to the
`(𝔤, K)`-module of `b`. This is the relation of the Library's
`ComplexLanglandsQuotientStatement`. -/
def IsComplexLanglandsParameter {n : ℕ} (b : Block ℂ n) (ds : List ComplexCharacterData) :
    Prop :=
  ds.length = n ∧ IsComplexLanglandsOrdered ds ∧
    ∃ A : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n) →ₗ[ℂ] b.KFinite,
      A ≠ 0 ∧ IsComplexStandardIntertwining n b.gkRep b.gkLie ds A

/-- The archimedean Langlands data of `GL_n(ℂ)`: characters
`z ↦ (z / ‖z‖)^l ‖z‖^{2t}` of `ℂ^×`, their inverses, the Library's pair factors
`complexPairLFactor` and `complexPairEpsilon` for `ψ_a = complexScaledCharacter a` and the
measure `complexSelfDualMeasure a`, the unitary characters (`Re t = 0`) as discrete blocks,
MW's parameter `t = l / 2` of the unitary character `z ↦ (z z̄)^{iα} (z / z̄)^{l / 2}`, and
genericity `IsComplexGenericGKModule` and unitarizability `IsComplexUnitarizableGKModule`. -/
def complexParameterSystem : ParameterSystem ℂ where
  Param := ComplexCharacterData
  dual := ComplexCharacterData.inverse
  exponentRe d := d.exponent.re
  IsParameter b ds := IsComplexLanglandsParameter b ds
  pairL := complexPairLFactor
  pairEpsilon xs ys a s :=
    complexPairEpsilon xs ys a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) s
  selfDualMeasure := Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal.complexSelfDualMeasure
  IsDiscrete d := d.exponent.re = 0
  discreteParameter d := (d.weight : ℝ) / 2
  IsGeneric {n} b := IsComplexGenericGKModule n b.gkLie
  IsUnitarizable {n} b := IsComplexUnitarizableGKModule n b.gkRep b.gkLie

/-! ### Parameters of blocks -/

variable {F : Type} [RCLike F] [MeasurableSpace F] (S : ParameterSystem F)
variable {N : ℕ} {B : BlockShape N}

/-- `ds i` is a Langlands parameter of `π_i` for every block. -/
def IsBlockParameters (π : Blocks F B) (ds : Fin B.length → List S.Param) : Prop :=
  ∀ i, S.IsParameter (π i) (ds i)

/-- The block `b` is tempered: it has a Langlands parameter all of whose blocks have exponent
of real part `0`. -/
def IsTemperedBlock {n : ℕ} (b : Block F n) : Prop :=
  ∃ ds : List S.Param, S.IsParameter b ds ∧ ∀ x ∈ ds, S.exponentRe x = 0

/-- The block `b` is a discrete series in MW's sense (§I.3) with parameter `t`: its Langlands
parameter is a single discrete block `x` with `discreteParameter x = t`. -/
def IsDiscreteSeriesBlock {n : ℕ} (b : Block F n) (t : ℝ) : Prop :=
  ∃ x : S.Param, S.IsParameter b [x] ∧ S.IsDiscrete x ∧ S.discreteParameter x = t

/-! ### The factor `r(σ, π, s)` -/

/-- The numerator `∏_{(i,j) ∈ inv(σ)} L(1 + s_i - s_j, π_i × π̃_j)⁻¹` of `r(σ, π, s)`, for
Langlands parameters `ds i` of the `π_i`: the product of the entire functions
`(pairL (ds i) (dual (ds j))).denominator` at `1 + s_i - s_j`. -/
def normalizingNumerator {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
    (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (1 + s ij.1 - s ij.2)

/-- The denominator `∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j)⁻¹ ε(s_i - s_j, π_i × π̃_j, ψ_a)`
of `r(σ, π, s)`, for Langlands parameters `ds i` of the `π_i`. -/
def normalizingDenominator {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param)
    (a : Fˣ) (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (s ij.1 - s ij.2) *
      (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) a (s ij.1 - s ij.2) : ℂ)

/-- `z` is the value `r(σ, π, s)` of MW's normalizing factor at a point `s` where it is
holomorphic, for `ψ_a`: for Langlands parameters `ds` of the blocks, some function `g`
analytic at `s` satisfies `g · normalizingDenominator = normalizingNumerator` near `s`, and
`z = g(s)`. -/
def IsNormalizingFactorValue (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B) (a : Fˣ)
    (s : Fin B.length → ℂ) (z : ℂ) : Prop :=
  ∃ ds : Fin B.length → List S.Param, IsBlockParameters S π ds ∧
    ∃ g : (Fin B.length → ℂ) → ℂ, AnalyticAt ℂ g s ∧
      (∀ᶠ t in 𝓝 s, g t * normalizingDenominator S σ ds a t = normalizingNumerator S σ ds t) ∧
      z = g s

/-- MW's normalizing factor `r(σ, π, ·)` for `ψ_a` is holomorphic at `s`. -/
def IsNormalizingFactorHolomorphicAt (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (a : Fˣ) (s : Fin B.length → ℂ) : Prop :=
  ∃ z, IsNormalizingFactorValue S σ π a s z

end Langlands.NormalizedIntertwining.Archimedean
