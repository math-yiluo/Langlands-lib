import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints
import Langlands.Representation.Jacquet.LocalizationTransport
import Langlands.Representation.LanglandsClassification.RegularOppositeLanglandsHead

/-! # Carrier comparisons for represented parabolic functors -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k]
  {G P M U : GroupScheme (Spec (CommRingCat.of k))}
  [TopologicalSpace k] [T2Space k] [IsAffineHom G.X.hom]

local instance carrierTransportAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)]
  [NonarchimedeanGroup (rationalPoints G)]

/-- Zero normalized Jacquet carrier is invariant under a cross-universe
equivalence of the original representations. -/
theorem jacquet_subsingleton_iff_of_equiv
    (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r))
    {π : SmoothRep.{0, u, v} ℂ (rationalPoints G)}
    {π' : SmoothRep.{0, u, w} ℂ (rationalPoints G)}
    (e : Representation.Equiv π.representation π'.representation) :
    Subsingleton ((jacquetFunctor p l r hp hr hl hmul).obj π) ↔
      Subsingleton ((jacquetFunctor p l r hp hr hl hmul).obj π') :=
  (Jacquet.Localization.representationEquiv (pointImage (r ≫ p)) 1 e).toEquiv.subsingleton_congr

/-- Raising an inducing carrier to contain the field universe leaves the
actual normalized induction isomorphic in its original output category. -/
def leviInductionUniverseLiftIso
    (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
    (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
    (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
    (hmul : IsIso (subgroupMultiplication l r)) :
    letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
    ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M),
      (leviInductionFunctor p l r hp hr hl hmul).obj ρ ≅
        (leviInductionFunctor p l r hp hr hl hmul).obj (SmoothRep.universeLift.{u} ρ) := by
  letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  intro ρ
  exact SmoothRep.mkIso
    (leviInductionEquivOfEquiv p l r hp hl hr hmul ρ (SmoothRep.universeLift.{u} ρ)
      (SmoothRep.universeLiftEquiv.{u} ρ))

end Langlands.Aubert.General.RepresentedParabolic
