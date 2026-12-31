import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumGramClassStatement

/-! # Spherical eigenvalues of a main discrete constituent -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Unramified
open Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation

namespace Langlands.Endoscopy.Tempered

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear K (Fin n))
  inferInstance

/-- Single cuspidal string at all the unramified places of one presentation.
The integer `m` can equal one. -/
def CriticalStringStatement : Prop :=
  GeneralLinearCuspidalDatumGramClassStatement →
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ),
    let G := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
    let hG := isConnectedReductive_generalLinear K (Fin (r + 1))
    ∀ P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure K G)),
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (canonicalL2RightAction K G centralSplitTorusCharacter hG) P →
      ∃ (m d : ℕ) (S : CuspidalOperatorRealization K d) (Q : CuspidalSpectralPresentation.{0,0} S),
        0 < m ∧ m * (d + 1) = r + 1 ∧ CuspidalPairPoles.IsTrivialOnSplitCentre S ∧
        ∀ (p : Langlands.Global.FinitePlace K) (hp : p ∉ Q.exceptional),
          ∃ (t : Eigenvalues (r + 1))
            (χ : SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ),
            (t : Multiset ℂˣ) =
              ∑ j : Fin m, (Eigenvalues.scale
                ((HeckeCharacter.normPower K (((m : ℂ) + 1) / 2 - ((j : ℕ) + 1 : ℂ))).finiteUniformizerValue p)
                (Q.spectralSystem.eigenvalues p hp) : Multiset ℂˣ) ∧
            HasSphericalHeckeCharacterOn (canonicalL2LocalAction K r p) P χ ∧
            ∀ i : Fin (r + 2), χ (standardHeckeElement (CompletionPadic.padicField p) r i) =
              standardHeckeScalar (CompletionPadic.padicField p) t i

end Langlands.Endoscopy.Tempered
