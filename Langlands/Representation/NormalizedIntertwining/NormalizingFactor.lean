import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.RankinSelberg.LanglandsQuotientLFactorStatement
import Langlands.Representation.RankinSelberg.LanglandsFactors
import Langlands.Representation.Category.Contragredient
import Langlands.Representation.RankinSelberg.RationalContinuation

/-!
# The Rankin–Selberg normalizing factor of the intertwining operators of `GL_N`

Mœglin–Waldspurger (1989), §I.1, p. 607, normalize `M(σ, π, s)` by
`r(σ, π, s) = ∏_{(i,j) ∈ inv(σ)} L(s_i - s_j, π_i × π̃_j) /
(L(1 + s_i - s_j, π_i × π̃_j) ε(s_i - s_j, π_i × π̃_j, ψ))`.
The L- and ε-factors of a pair of irreducible representations are the Library's
factors through Langlands data, `IsLanglandsPairLPolynomial` and
`IsLanglandsPairEpsilonFactor`, recorded as relations. The factor `r` is a rational
function of the `q^{-s_i}`, given here by its numerator and denominator, its Laurent
presentations and its values at points of holomorphy. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

/-! ### Pair factors of blocks of arbitrary rank -/

/-- `L(s, π × π') = 1 / P(q^{-s})` for irreducible representations `π` of `GL_n(F)` and
`π'` of `GL_t(F)`: the relation `IsLanglandsPairLPolynomial` when both ranks are positive,
and `False` when one of them is zero. -/
def IsBlockPairLPolynomial {n t : ℕ}
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (P : ℂ[X]) : Prop :=
  match n, t, π, π' with
  | _ + 1, _ + 1, π, π' => RankinSelberg.IsLanglandsPairLPolynomial.{uF, uV, uV} F ψ ν.val π π' P
  | _, _, _, _ => False

/-- `ε(s, π × π', ψ) = c q^{-ms}` for `e = (c, m)` and irreducible representations `π` of
`GL_n(F)` and `π'` of `GL_t(F)`: the relation `IsLanglandsPairEpsilonFactor` when both
ranks are positive, and `False` when one of them is zero. -/
def IsBlockPairEpsilonFactor {n t : ℕ}
    (π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
    (π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier))
    (e : ℂˣ × ℤ) : Prop :=
  match n, t, π, π' with
  | _ + 1, _ + 1, π, π' =>
    RankinSelberg.IsLanglandsPairEpsilonFactor.{uF, uV, uV} F ψ ν.val π π' e
  | _, _, _, _ => False

/-! ### The pairs of `inv(σ)` -/

variable {F} {N : ℕ} {B : BlockShape N}

/-- The smooth contragredient `π̃_j` of a block. -/
def contragredientBlock (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (j : Fin B.length) :
    letI := F.canonicalTopologicalData.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size j) F.Carrier) :=
  letI := F.canonicalTopologicalData.topology
  letI := F.canonicalTopologicalData.generalLinearTopologicalGroup (B.size j)
  (π j).contragredient

variable (F)

/-- `L` and `e` are the Rankin–Selberg L-polynomials and ε-monomials of the pairs
`π_i × π̃_j` for `(i, j) ∈ inv(σ)`, the pairs `i < j` with `σ j < σ i`. -/
def IsInversionPairFactors (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (L : Fin B.length → Fin B.length → ℂ[X])
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ) : Prop :=
  ∀ ij ∈ permutationInversions B.length σ,
    IsBlockPairLPolynomial.{uF, uV} F ψ ν (π ij.1) (contragredientBlock π ij.2) (L ij.1 ij.2) ∧
    IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (π ij.1) (contragredientBlock π ij.2)
      (e ij.1 ij.2)

/-! ### The factor `r(σ, π, s)` -/

variable {F}
variable (T : F.TopologicalData)

/-- The value of a Laurent polynomial in the `q^{-t_i}`, written as a polynomial `P` in
variables `X_{inl i}` and `X_{inr i}`, at `X_{inl i} = q^{-t_i}` and `X_{inr i} = q^{t_i}`. -/
def laurentEval {ι : Type} (P : MvPolynomial (ι ⊕ ι) ℂ) (t : ι → ℂ) : ℂ :=
  MvPolynomial.eval
    (Sum.elim (fun i => RankinSelberg.spectralPoint T.residueCardinality (t i))
      (fun i => RankinSelberg.spectralPoint T.residueCardinality (-t i))) P

/-- The numerator `∏_{(i,j) ∈ inv(σ)} P_{ij}(q^{-(1 + s_i - s_j)})` of `r(σ, π, s)`, that is,
`∏ L(1 + s_i - s_j, π_i × π̃_j)⁻¹` when `L(x, π_i × π̃_j) = 1 / P_{ij}(q^{-x})`. -/
def normalizingNumerator {m : ℕ} (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X])
    (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (L ij.1 ij.2).eval (RankinSelberg.spectralPoint T.residueCardinality (1 + s ij.1 - s ij.2))

/-- The denominator `∏_{(i,j) ∈ inv(σ)} P_{ij}(q^{-(s_i - s_j)}) c_{ij} q^{-m_{ij}(s_i - s_j)}`
of `r(σ, π, s)`, that is, `∏ L(s_i - s_j, π_i × π̃_j)⁻¹ ε(s_i - s_j, π_i × π̃_j, ψ)` when
`L(x, π_i × π̃_j) = 1 / P_{ij}(q^{-x})` and `ε(x, π_i × π̃_j, ψ) = c_{ij} q^{-m_{ij} x}`. -/
def normalizingDenominator {m : ℕ} (σ : Equiv.Perm (Fin m)) (L : Fin m → Fin m → ℂ[X])
    (e : Fin m → Fin m → ℂˣ × ℤ) (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions m σ,
    (L ij.1 ij.2).eval (RankinSelberg.spectralPoint T.residueCardinality (s ij.1 - s ij.2)) *
      RankinSelberg.epsilonMonomial T.residueCardinality (e ij.1 ij.2).1 (e ij.1 ij.2).2
        (s ij.1 - s ij.2)

/-- A presentation `a / b` of `r(σ, π, ·) = normalizingNumerator / normalizingDenominator`
for the pair factors `L`, `e` by Laurent polynomials `a`, `b` in the `q^{-s_i}` (evaluated
with `laurentEval`): `b` is not the zero function, and
`a(s) · normalizingDenominator(s) = b(s) · normalizingNumerator(s)` for every `s`. -/
def IsNormalizingFactorPresentation {m : ℕ} (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ)
    (a b : MvPolynomial (Fin m ⊕ Fin m) ℂ) : Prop :=
  (∃ s : Fin m → ℂ, laurentEval T b s ≠ 0) ∧
    ∀ s : Fin m → ℂ,
      laurentEval T a s * normalizingDenominator T σ L e s =
        laurentEval T b s * normalizingNumerator T σ L s

variable (F) in
/-- `z` is the value `r(σ, π, s)` of MW's normalizing factor at a point `s` where it is
holomorphic: for the Rankin–Selberg pair factors `L`, `e` of the pairs in `inv(σ)`,
`z = a(s) / b(s)` for a presentation `a / b` of `r(σ, π, ·)` with `b(s) ≠ 0`. -/
def IsNormalizingFactorValue (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)
    (z : ℂ) : Prop :=
  ∃ (L : Fin B.length → Fin B.length → ℂ[X]) (e : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (a b : MvPolynomial (Fin B.length ⊕ Fin B.length) ℂ),
    IsInversionPairFactors F ψ ν σ π L e ∧
      IsNormalizingFactorPresentation F.canonicalTopologicalData σ L e a b ∧
      laurentEval F.canonicalTopologicalData b s ≠ 0 ∧
      z = laurentEval F.canonicalTopologicalData a s / laurentEval F.canonicalTopologicalData b s

variable (F) in
/-- MW's normalizing factor `r(σ, π, ·)` is holomorphic at `s`. -/
def IsNormalizingFactorHolomorphicAt (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (s : Fin B.length → ℂ) :
    Prop :=
  ∃ z, IsNormalizingFactorValue F ψ ν σ π s z

end Langlands.NormalizedIntertwining
