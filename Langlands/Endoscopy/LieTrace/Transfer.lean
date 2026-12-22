import Langlands.Endoscopy.LieKernel.Comparison

/-! Transfer on the Lie algebra in the discriminant normalization. -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation SimultaneousTransfer LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

section General
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F}

/-- Absolute convergence on every regular orbit, for the chosen quotient measures. -/
def Converges (P : Kernel G ψ) : Prop :=
  ∀ (x : Space G) (hx : Regular G x) (f : SchwartzBruhat (Space G)),
    Integrable (ActionOrbital.orbitFunction (rationalPoints G) x f.val) (P.measures x hx).ν

/-- Matching at all prescribed rows, including rows with empty image fibre. -/
def OrdinaryMatches (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H)
    (P : Kernel G ψ) (Q : Kernel H ψ) (f : SchwartzBruhat (Space G))
    (h : SchwartzBruhat (Space H)) : Prop :=
  ∀ y ∈ D.rows, Nonempty (Orbits G {x | D.image y x}) ∧ Nonempty (Orbits H (stable H K y)) ∧
    ∀ (X : Orbits G {x | D.image y x}) (Y : Orbits H (stable H K y)),
      (∑ i, D.Δ y (X.point i) * P.J (X.point i) f) = ∑ j, Q.J (Y.point j) h

/-- Every source test admits one target test simultaneously on all rows. -/
def OrdinaryTransfer (K : Type u) [Field K] [Algebra F K] (D : OrdinaryData G H)
    (P : Kernel G ψ) (Q : Kernel H ψ) : Prop :=
  ∀ f, ∃ h, OrdinaryMatches K D P Q f h
end General

section Nonstandard
open Nonstandard
variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [CharZero K] [Algebra F K]
  {A B : DiagramPinned F K} {ψ : UnitaryAdditiveCharacter F}

/-- Equality of normalized stable orbital integrals, for every pair of transversals. -/
def NormalizedMatches (T : LeviTriple A B) (P : Kernel A.group ψ) (Q : Kernel B.group ψ)
    (f : SchwartzBruhat A.lie) (h : SchwartzBruhat B.lie) : Prop :=
  ∀ X, ToralRegular X → (stableToralClass A.pin X).Nonempty →
    (stableToralClass B.pin (T.lieMap X)).Nonempty →
    Nonempty (Orbits A.group (stableToralClass A.pin X)) ∧
    Nonempty (Orbits B.group (stableToralClass B.pin (T.lieMap X))) ∧
    ∀ (D : Orbits A.group (stableToralClass A.pin X))
      (E : Orbits B.group (stableToralClass B.pin (T.lieMap X))),
      (∑ i, P.J (D.point i) f) = ∑ j, Q.J (E.point j) h

/-- Both transfer directions for a fixed triple and the same measure choices. -/
def NormalizedTransfer (T : LeviTriple A B) (P : Kernel A.group ψ) (Q : Kernel B.group ψ) : Prop :=
  (∀ f, ∃ h, NormalizedMatches T P Q f h) ∧ (∀ h, ∃ f, NormalizedMatches T P Q f h)
end Nonstandard

end Langlands.Endoscopy.LieTrace
