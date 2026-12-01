import Langlands.Automorphic.GeneralLinearResidualHeckeCharacterProof
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationReduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityLandauReduction
import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairPoleProof

/-! # Discrete Hecke isolation of a cuspidal representation of `GL_n`

An irreducible closed invariant subspace of `L²([GL_{r+1}])` whose spherical Hecke characters
agree, at almost every finite place, with those of a cuspidal realization `S` trivial on the
positive split centre is the closure of the `L²` classes of the forms of `S`. Noncuspidal
summands are excluded by `generalLinearResidualHeckeCharacter` and Jacquet–Shalika constituent
recovery; cuspidal summands are identified by `eq_cuspidalRealizationClosure_of_le_cusp`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre TraceFormula.HeckeIsolation
open Langlands.Unramified

local instance heckeIsolationAffine (F : Type) [Field F] (d : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin d) (CommRingCat.of F)
local instance heckeIsolationSmooth (F : Type) [Field F] (d : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin d) (CommRingCat.of F)

/-- **Hecke isolation from constituent recovery.** Constituent recovery at universe level zero
and the spherical Hecke characters of noncuspidal discrete summands give discrete Hecke
isolation. -/
theorem generalLinearDiscreteCuspidalHeckeIsolation_of_recovery
    (hRecovery : Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{0, 0}) :
    GeneralLinearDiscreteCuspidalHeckeIsolationStatement := by
  intro F _ _ _ r S hS P hirr E hHecke
  refine ⟨generalLinearCanonicalCuspidalFormClass F r S hS, ?_⟩
  obtain ⟨A⟩ := exists_cuspidalSpectralPresentation.{0} F r S
  have hRec := recoveryAt_of_statement (F := F) hRecovery
  have hP : P ≤ canonicalFullAEL2CuspidalSubmodule F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))
      centralSplitTorusCharacter parabolicDynamic
      (isConnectedReductive_generalLinear F (Fin (r + 1))) := by
    by_contra hP
    obtain ⟨m, c, t, s, hm, -, ht, hts, hχs⟩ := generalLinearResidualHeckeCharacter F r P hirr hP
    have hEq : A.spectralSystem.SameEulerPolynomials s := by
      filter_upwards [E.finite_toSet.eventually_cofinite_notMem] with p hp ha hs
      obtain ⟨χ, hχP, hχS⟩ := hHecke p hp
      change (A.spectralSystem.eigenvalues p ha).eulerPolynomial =
        (s.eigenvalues p hs).eulerPolynomial
      apply congrArg Eigenvalues.eulerPolynomial
      apply eq_of_standardHeckeScalar_eq (CompletionPadic.padicField p)
      intro i
      rw [standardHeckeScalar_of_realization_character F r S A p ha hχS, hχs p hs χ hχP i]
    apply not_sameEulerPolynomials_of_card_ne_one hRec
      (hasSpectralSystem_ofFixedRank F r S A) c t ht _ s hts hEq
    simpa using (Nat.ne_of_gt hm)
  exact eq_cuspidalRealizationClosure_of_le_cusp F r S P hirr E hHecke hRec A hP

/-- **Discrete Hecke isolation.** An irreducible closed invariant subspace of
`L²([GL_{r+1}])` sharing spherical Hecke characters with a cuspidal realization `S`, trivial on
the positive split centre, at almost every finite place is the closure of the `L²` classes of
the forms of `S`. Constituent recovery comes from the completed pair poles
(`CuspidalPairPoles.cuspidalPairPole`) and absolute convergence
(`cuspidalPairAbsoluteConvergence`) through `cuspidalSpectralRigidityLandauReduction`. -/
theorem generalLinearDiscreteCuspidalHeckeIsolation :
    GeneralLinearDiscreteCuspidalHeckeIsolationStatement :=
  generalLinearDiscreteCuspidalHeckeIsolation_of_recovery
    ((Automorphic.Unramified.cuspidalSpectralRigidityLandauReduction.{0, 0}
      cuspidalPairAbsoluteConvergence).1 CuspidalPairPoles.cuspidalPairPole).2.2

end Langlands.Automorphic.DiscreteHeckeIsolation
