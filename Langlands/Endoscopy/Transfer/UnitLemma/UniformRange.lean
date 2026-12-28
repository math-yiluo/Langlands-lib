import Langlands.Endoscopy.LieTrace.OrdinaryUnit
import Langlands.Endoscopy.Nonstandard.UnitTransfer
import Langlands.Endoscopy.Weighted.LocalExponential

/-! # A simultaneous range for the two Lie identities in unramified descent -/

noncomputable section
namespace Langlands.Endoscopy.Transfer.UnitLemma

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality LieKernel HarmonicAnalysis MeasureTheory TransferFactor Parameter LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel

/-- Ordinary Lie transfers for source groups of dimension at most `d`. -/
def OrdinaryUnits (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (d : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G G H) (D : OrdinaryData G H),
    C.PinnedDuality → OrdinaryGeometry C D → (∀ g, C.twist g = g) → (∀ σ, C.u σ = 1) →
    Module.finrank F (Additive (lieKernel G F)) ≤ d →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F G) (M₂ : IntegralModel ↥𝒪[F] F H),
      IsReductive M₁.group → IsReductive M₂.group →
      (∀ y x, D.image y x → x ∈ hyperspecialLattice M₁ → lieDiscriminantFactor F x = 1 →
        D.Δ y x = 1) →
      ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
        P.dg.val (M₁.integralPoints : Set (rationalPoints G)) = 1 →
        Q.dg.val (M₂.integralPoints : Set (rationalPoints H)) = 1 →
        (∀ y x, D.image y x → OrdinaryMeasuresCorrespond C P Q y x) →
        ∀ (f : SchwartzBruhat (Space G)) (h : SchwartzBruhat (Space H)),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          OrdinaryMatches K D P Q f h

section Nonstandard
open Nonstandard Langlands.AlgebraicGeometry.PointTopology
attribute [local instance] pointTopology pointMeasurable

/-- Nonstandard Lie transfers with both groups of dimension at most `d`. -/
def NonstandardUnits (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (d : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : Triple A B),
    Module.finrank F A.lie ≤ d → Module.finrank F B.lie ≤ d →
    (∀ i, 0 < T.b i ∧ RatPrimeUnit (ringChar (LocalField.ResidueField F)) (T.b i)) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group),
      IsReductive M₁.group → IsReductive M₂.group →
      ∀ (dg : AmbientHaar A) (dh : AmbientHaar B),
        dg.val (M₁.integralPoints : Set (rationalPoints A.group)) = 1 →
        dh.val (M₂.integralPoints : Set (rationalPoints B.group)) = 1 →
        ∀ (f : LieTest A) (h : LieTest B),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          T.toLeviTriple.Matches dg dh f h

end Nonstandard

open CharZeroLocalField

/-- The bound on the two Lie identities and on a finite set of nonzero rational
scales is independent of ramification. The exponential bound also uses `e`.
The same estimates apply to all affine groups within the dimension bound. -/
def UniformRangeStatement : Prop :=
  LieTrace.OrdinaryUnitStatement → Nonstandard.NonstandardUnitStatement →
  ∀ (d : ℕ) (scales : Finset ℚ), ∃ N : ℕ,
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F], N < residueChar F →
    2 < residueChar F ∧ OrdinaryUnits F d ∧ NonstandardUnits F d ∧
    (∀ q ∈ scales, q ≠ 0 → Nonstandard.RatPrimeUnit (residueChar F) q) ∧
    ∀ e : ℕ, 0 < e → FML.ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ) →
      d * (d + 1).factorial * e + 1 < residueChar F →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        [LocallyOfFiniteType G.X.hom],
        Module.finrank F (Additive (lieKernel G F)) ≤ d → WaldspurgerGroupBound F G

end Langlands.Endoscopy.Transfer.UnitLemma
