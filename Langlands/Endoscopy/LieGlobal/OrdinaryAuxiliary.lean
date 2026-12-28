import Langlands.Endoscopy.LieTrace.OrdinaryUnit
import Langlands.Global.FiniteCompletionIntegers

/-! # Ordinary Lie unit transfer outside a finite set of places -/

noncomputable section
namespace Langlands.Endoscopy.LieGlobal

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality LieKernel LieTrace HarmonicAnalysis MeasureTheory Global
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel

/-- Simultaneous ordinary unit identities of absolute rank at most `n`, with
unramified factors and matching torus measures. -/
def OrdinaryUnitsAt (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G G H) (D : OrdinaryData G H),
    C.PinnedDuality → OrdinaryGeometry C D → (∀ g, C.twist g = g) → (∀ σ, C.u σ = 1) →
    Module.finrank ℤ (cocharacterLattice C.pinS.toSplitPinning.torus) ≤ n →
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

/-- One finite exceptional set, including the prescribed place and any given
bad places, before choosing the auxiliary data, tests and regular parameters. -/
def OrdinaryAuxiliaryUnits : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (v₀ : FinitePlace k) (bad : Finset (FinitePlace k))
    (n L : ℕ), ∃ S : Finset (FinitePlace k), v₀ ∈ S ∧ bad ⊆ S ∧
      ∀ v : FinitePlace k, v ∉ S →
        letI := FiniteCompletion.valuativeRel v
        letI := FiniteCompletion.isNonarchimedeanLocalField v
        letI : CharZero (FiniteCompletion k v) := Algebra.charZero_of_charZero k _
        L < ringChar (LocalField.ResidueField (FiniteCompletion k v)) ∧
        OrdinaryUnitsAt (FiniteCompletion k v) n

/-- Specialization of the uniform ordinary Lie unit identity to auxiliary completions. -/
def OrdinaryAuxiliaryUnitStatement : Prop :=
  OrdinaryUnitStatement → OrdinaryAuxiliaryUnits

end Langlands.Endoscopy.LieGlobal
