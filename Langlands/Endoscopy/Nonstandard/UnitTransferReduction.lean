import Langlands.Endoscopy.Nonstandard.UnitTransfer
import Langlands.Endoscopy.Nonstandard.TripleSumTransfer
import Langlands.Endoscopy.Nonstandard.FullLeviTransfer
import Langlands.Ngo.Nonstandard.FundamentalLemma
import Langlands.Ngo.Nonstandard.PairedCharacteristic

/-! # From Ngô's equal-characteristic identity to the unit identity in characteristic zero -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory
open scoped _root_.CategoryTheory.MonObj ValuativeRel

attribute [local instance] pointTopology pointMeasurable

/-- Ngô's Theorem 1.12.7 gives the Laurent identity at the full Levi pair
whenever the residue characteristic is good for the isogeny and both based
root data. -/
def NgoFullLeviStatement : Prop :=
  Langlands.Ngo.NonstandardStatement.{0,0,0,0,0,0} →
  ∀ {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {Γ : Type} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ), M.first = Set.univ → M.second = Set.univ →
    ∀ (k : Type) [Field k] [Finite k], Langlands.Ngo.Nonstandard.GoodResidueCharacteristic ψ k →
      LaurentPairedInput M k

/-- Waldspurger §4.10 with stable sums only: the conclusion of
`NonstandardUnitStatement` with `LeviTriple.SumsMatch` in place of
`LeviTriple.Matches`. -/
def NonstandardUnitSumsStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∀ (dg : AmbientHaar A) (dh : AmbientHaar B),
        dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
        dh.val (M₂.integralPoints : Set (rationalPoints B.group)) = 1 →
        ∀ (f : LieTest A) (h : LieTest B),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          T.toLeviTriple.SumsMatch dg dh f h

/-- The realization in characteristic zero. For residue characteristic larger
than a bound depending only on the rank, a nonstandard triple with positive
`p`-unit scales and hyperspecial data gives a common unramified action on the
pair of based root data of `T.j`, the full Levi pair, and two unramified
stable Lie families over `F` with an invariant frame. The residue
characteristic is good for `T.j`, the lattices of `T.j` agree at `p`, and the
full-Levi identity of the two families gives equality of the stable sums of
the two hyperspecial indicators. -/
def UnitRealizationStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank ℤ A.datum.X ≤ n → Module.finrank ℤ B.datum.X ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∀ (dg : AmbientHaar A) (dh : AmbientHaar B),
        dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
        dh.val (M₂.integralPoints : Set (rationalPoints B.group)) = 1 →
        ∀ (f : LieTest A) (h : LieTest B),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          2 < ringChar (LocalField.ResidueField F) ∧
          WaldspurgerGood n (ringChar (LocalField.ResidueField F)) ∧
          T.j.LatticeCompatible (ringChar (LocalField.ResidueField F)) ∧
          Langlands.Ngo.Nonstandard.GoodResidueCharacteristic T.j (LocalField.ResidueField F) ∧
          ∃ (Γ : Type) (_ : Group Γ) (_ : Finite Γ) (ρ : CommonAction T.j Γ) (M : LeviPair ρ)
            (π : UnramifiedQuotient F Γ) (V : Type) (_ : NormedAddCommGroup V)
            (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
            (e : V ≃ₗ[ℝ] RealCocharacters A.datum) (U : StableLieFamily M.levi₁ π e)
            (W : StableLieFamily M.levi₂ π (e.trans (realPush T.j))),
            M.first = Set.univ ∧ M.second = Set.univ ∧ U.Unramified ∧ W.Unramified ∧
              InvariantFrame ρ.first e ∧
              (FullLeviIdentity M U W → T.toLeviTriple.SumsMatch dg dh f h)

/-- Ngô's Theorem 1.12.7 and the single hyperspecial facet comparison give
Waldspurger §4.10 for stable sums. -/
def NonstandardUnitReductionStatement : Prop :=
  Langlands.Ngo.NonstandardStatement.{0,0,0,0,0,0} →
  WeightedFacetIndependenceStatement.{0,0,0,0,0,0,0,0} →
  NonstandardUnitSumsStatement

/-- Existence of matched measure families and absolute convergence complete
the stable sum identity to `NonstandardUnitStatement`. -/
def NonstandardUnitAssemblyStatement : Prop :=
  NonstandardUnitSumsStatement → TripleMatchedFamiliesStatement →
    StableFamilyConvergesStatement → NonstandardUnitStatement

end Langlands.Endoscopy.Nonstandard
