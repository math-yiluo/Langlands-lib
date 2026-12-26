import Langlands.Stabilization.Local.Archimedean.RhoFamily
import Langlands.Stabilization.Local.Archimedean.RationalWeightedCharacter
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviProduct

/-! # The weighted character as a single Levi sum of rational weighted characters (MW IX.5.4 (3))

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.4, printed
pp. 1068–1069. MW observe that the `(G̃, M̃)`-family `ρ(π_λ : Λ, P̃')` of their formula (2) has a
particular form to which corollary 6.5 of their reference [2] applies, so that
`M^{G̃}_{M̃}(π_λ) = ∑_{L̃ ∈ 𝓛(M̃)} ρ^{L̃}_{M̃}(π_λ) M^{rat,G̃}_{L̃}(π_λ)`, and, by the compatibility of
the intertwining operators with induction, their formula (3)
`J^{G̃}_{M̃}(π̃_λ, f) = ∑_{L̃ ∈ 𝓛(M̃)} ρ^{L̃}_{M̃}(π_λ) J^{rat,G̃}_{L̃}(Ind^{L̃}_{Q̃}(π̃_λ), f)`.

The particular form is that of the Library's `scalarChambers`: in the chamber `S` of `P̃'`, the
product of rank-one factors `p_α(Λ(α|_a))` over the roots `α` of a fixed set `A` that are positive
for `S`. For `ρ(π_λ : Λ, P̃')` the set `A` consists of the opposites `α = -e` of the real roots
`e ∈ T` positive for `P̃`, since `e` is not positive for `S` exactly when `-e` is; the factor of
`α = -e` is `c_e(⟨iΛ, ě_{M̃}⟩) = c_e(-i (2/⟪α, α⟫) Λ(α|_a))` (`rhoShift`). The single Levi sum for
such products is the Library's `LeviProductStatement`, which this module uses as a hypothesis. -/

noncomputable section

open Complex Filter Classical
open scoped RealInnerProductSpace Topology
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting
open Langlands.TraceFormula.Ordinary.WeightedCharacter
  (LeviProductStatement scalarChambers leviCoefficient weight HasWeight IsFamilyGerm)

namespace Langlands.Stabilization.Local.Archimedean

universe u v w

section Shifts

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The rank-one factor of `ρ(π_λ : iΛ, P̃')` attached to the root `α = -e`, `e ∈ T`, as a function
of `t = Λ(α|_a)`: `c_e(⟨iΛ, ě_{M̃}⟩) = c_e(-i (2/⟪α, α⟫) t)`, with the integer `N e` and the
number `x e` of the root `e = -α`. -/
def rhoShift (N : E → ℕ) (x : E → ℂ) (α : E) (t : ℝ) : ℂ :=
  rhoCorrection (N (-α)) (x (-α)) (-(I * (((2 / ⟪α, α⟫ : ℝ) : ℂ) * t)))

/-- `ρ^{L̃}_{M̃}(π_λ)`: the value at `0` of the `(L̃, M̃)`-family formed by the factors `rhoShift` of
the roots of `L`, in the form of the Library's `leviCoefficient`. -/
def rhoLeviCoefficient (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ)
    (x : E → ℂ) (L : Submodule ℝ E) : ℂ :=
  leviCoefficient R a L (T.image Neg.neg) (rhoShift N x)

end Shifts

namespace IntertwiningFamily

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A]
  [Algebra ℂ A]

/-- `J^{rat,G̃}_{L̃}(Ind^{L̃}_{Q̃}(π̃_λ), f)`: the value at `0` of the `(G̃, L̃)`-family induced from the
rational trace family, `c_{Q'}(Λ) = c_{P'}(Λ)` for `Q' ∈ 𝓟(L̃)` and a chamber `P' ⊆ Q'` of `a`
(the Library's `inducedFamily`). -/
def inducedRationalWeightedCharacter (R : Finset E) (F : IntertwiningFamily a V A)
    (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V) (L : Submodule ℝ E) : ℂ :=
  weight R L (inducedFamily R L a (F.ratTraceFamily tr I l))

end IntertwiningFamily

open IntertwiningFamily

/-- MW IX.5.4 (3). Let `T` be a finite set of roots with nonzero restriction to `a` and let no
`x e` (`e ∈ T`) be an integer.
* The family `ρ(π_λ : iΛ, P̃')` = `rhoChambers a T N x` agrees on the chambers of `a` with
  `scalarChambers` for the opposite roots `T.image Neg.neg ⊆ R` and the factors `rhoShift N x`,
  which are real analytic at `0` with value `1`.
* Given the Library's `LeviProductStatement`: for every chamber family `c` that agrees near `0`
  with a smooth `(G̃, M̃)`-family, the value at `0` of the product of `ρ(π_λ : iΛ, P̃')` with `c` is
  `∑_{L} ρ^{L̃}_{M̃}(π_λ) · w_L(c^L)`, with `c^L` the induced `(G̃, L̃)`-family; and for an intertwining
  family whose scalar family is `ρ(π_λ : iΛ, P̃')`, whose factors `ρ_{P|P'}`, `ρ_{P'|P}` do not
  vanish near `0`, and whose rational trace family agrees near `0` with a smooth
  `(G̃, M̃)`-family, `J^{G̃}_{M̃}(π̃_λ, f) = ∑_{L} ρ^{L̃}_{M̃}(π_λ) J^{rat,G̃}_{L̃}(Ind^{L̃}_{Q̃}(π̃_λ), f)`. -/
def RhoLeviExpansionStatement : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ (T : Finset E) (N : E → ℕ) (x : E → ℂ),
    (∀ β ∈ T, β ∈ R ∧ restrictedRoot a β ≠ 0) → (∀ β ∈ T, ∀ n : ℤ, x β ≠ n) →
    (∀ S ∈ parabolics R a, ∀ Λ : StrongDual ℝ a,
        rhoChambers a T N x S Λ = scalarChambers a (T.image Neg.neg) (rhoShift N x) S Λ) ∧
    T.image Neg.neg ⊆ R ∧
    (∀ α ∈ T.image Neg.neg, AnalyticAt ℝ (rhoShift N x α) 0 ∧ rhoShift N x α 0 = 1) ∧
    (LeviProductStatement.{v} →
      (∀ c : Finset E → StrongDual ℝ a → ℂ, IsFamilyGerm R a c →
        HasWeight R a (familyMul a (rhoChambers a T N x) c)
          (∑ L ∈ leviSpaces R a,
            rhoLeviCoefficient R a T N x L * weight R L (inducedFamily R L a c))) ∧
      ∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]
        (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ) (I : A) (l : V),
        (∀ P' ∈ parabolics R a, ∀ Λ : StrongDual ℝ a,
          F.rhoFamily P' l Λ = rhoChambers a T N x P' Λ) →
        (∀ P' ∈ parabolics R a, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), F.RhoNonvanishing P' l Λ) →
        IsFamilyGerm R a (F.ratTraceFamily tr I l) →
        F.weightedCharacter R tr I l =
          ∑ L ∈ leviSpaces R a,
            rhoLeviCoefficient R a T N x L * F.inducedRationalWeightedCharacter R tr I l L)

end Langlands.Stabilization.Local.Archimedean
