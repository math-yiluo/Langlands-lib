import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourcePlancherel
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardTemperedInductionAtProof

/-! # Proof that the general source statements give the `GL_n` statement -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel
open Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

set_option maxHeartbeats 4000000 in
/-- The general source statements give Waldspurger's Plancherel theorem for
`GL_n` at the standard integral compact. -/
theorem generalLinearSourcePlancherelReduction :
    GeneralLinearSourcePlancherelReductionStatement.{u, uV} := by
  intro hcont hiso hinv hsurj hchar F _ _ _ _ n ν hstrict
  dsimp only
  intro K hKeq
  obtain ⟨L, hLK, hLc, hSV, -, hbasis, hcover, -⟩ := generalLinearPacketCompact F n ν hstrict
  have hKL : K = L := OpenSubgroup.toSubgroup_injective (hKeq.trans hLK.symm)
  subst hKL
  obtain ⟨hspecial, hPK, -⟩ := generalLinearIntegralCompact F n ν hstrict
  rw [← hKeq] at hspecial hPK
  refine ⟨hLc, hPK, hspecial, hSV, ?_⟩
  have hG := isConnectedReductive_generalLinear F (Fin n)
  have : LocallyOfFiniteType
      (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
    have := IsConnectedReductive.smooth hG
    inferInstance
  have hi := GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  have hν : IsGenericCocharacter
      (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)) ν :=
    (GroupScheme.GeneralLinear.isGenericCocharacter_diagonalTorus_iff F ν).mpr
      hstrict.injective
  intro N _ ρ hρ T _ a ha _ _ _ _ mu _ _ d hd hmu hindex C Q hQ
  have hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hLc)
      (rationalXi hLc hPK) (rationalHeight (F := F) ρ) := by
    exact rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F _ hG
      _ _ hi ν hν K.toSubgroup K.isOpen hLc hbasis hcover
      K.toSubgroup K.isOpen hLc hPK N ρ hρ (RationalDynamicSource.ambientHaar K hLc)
  have hT : ∀ (p : SemistandardSpectralIndex
        (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)))
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hLc hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation := fun p A hsq =>
    temperedInductionAt hLc hPK ρ A _
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) (mu p)
      hG hi hν hspecial hρ hsq
  have hsynth : GlobalSynthesis.SchwartzMembershipStatement hG a ha mu d C.presentation hindex Q
      K hLc hLc hPK ρ :=
    GlobalSynthesis.schwartzMembership_of_componentContinuity hG a ha mu d C.presentation hindex
      Q K hLc hLc hPK ρ
      (hcont F _ hG _ _ hi ν hν K hLc hPK hSV N ρ hρ T a ha mu d hd hmu hindex
        C.presentation Q hQ)
  exact ⟨hiso F _ hG _ _ hi ν hν K hLc hPK hSV N ρ hρ T a ha mu d hd hmu hindex C Q hQ,
    hinv F _ hG _ _ hi ν hν K hLc hPK hSV N ρ hρ T a ha mu d hd hmu hindex C Q hQ,
    ⟨hsynth, hsurj F _ hG _ _ hi ν hν K hLc hPK hSV N ρ hρ T a ha mu d hmu hindex C Q hsynth
      hspecial hd hQ⟩,
    hT, hsw, hchar F _ hG _ _ hi ν hν K hLc hPK hSV N ρ hρ T a ha mu d hmu hT hsw C hindex Q
      hd hQ⟩

end Langlands.HarishChandraSchwartz
