import Langlands.Endoscopy.Tempered.CriticalStringStatement
import Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentFromGram
import Langlands.Automorphic.GeneralLinearResidualIntervalComponentFromDatum
import Langlands.Automorphic.GeneralLinearResidualIntervalComponentReduction
import Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportReductionProof
import Langlands.Automorphic.GeneralLinearCanonicalSummandRealizationProof
import Langlands.Automorphic.GeneralLinearResidualSpehConstituentReductionProof
import Langlands.Automorphic.GeneralLinearResidualSpehHeckeDataReductionProof
import Langlands.Automorphic.GeneralLinearL2SphericalHeckeCharacterProof
import Langlands.Automorphic.GeneralLinearCuspidalSummandPresentation

/-! # A uniform spherical description in the cuspidal and residual cases -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Unramified
open Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Global.CuspidalPairFunctionalEquation
open Langlands.Global.CompletionPadic (padicField)

namespace Langlands.Endoscopy.Tempered

private theorem residual_string (hg : GeneralLinearCuspidalDatumGramClassStatement) :
    GeneralLinearResidualSpehHeckeDataStatement.{0} :=
  generalLinearResidualSpehHeckeDataReduction generalLinearL2SphericalHeckeCharacter
    (generalLinearResidualSpehConstituentReduction generalLinearCanonicalSummandRealization
      (generalLinearResidualSpehCuspidalSupportReduction
        (generalLinearResidualSpehDatum_of_intervalComponent
          (generalLinearResidualIntervalComponent_of_cuspidalDatum generalLinearCuspidalDatumDetection
            (generalLinearCuspidalDatumIntervalComponent_of_gramClass hg)))))

variable {K : Type} [Field K] [NumberField K]

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions K n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions K n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions K n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms K n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions K n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) (S : OperatorRealization K n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _
private local instance (n : ℕ) (p : Langlands.Global.FinitePlace K) (L : LocalRealization K n p) :
    AddCommGroup L.Space := Submodule.addCommGroup _

set_option backward.isDefEq.respectTransparency false in
theorem criticalString : CriticalStringStatement := by
  intro hg F _ _ _ r G hG P hP
  let : LocallyOfFiniteType G.X.hom := by
    have := IsConnectedReductive.smooth hG
    infer_instance
  by_cases hc : P ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hG
  · obtain ⟨S, j, hj, hf, hcl, hi⟩ := generalLinearCanonicalCuspidalSummandRealization F r P hP hc
    have hS := isTrivialOnSplitCentre_of_hasPositiveDescent F r S
      (fun f => ⟨(hf f).choose, (hf f).choose_spec.1⟩)
    obtain ⟨B, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r S
    obtain ⟨Q, hQ⟩ := S.exists_presentation_of_finiteSlice B hI hA
    refine ⟨1, r, S, Q, by decide, one_mul _, hS, ?_⟩
    intro p hp
    let t := Q.spectralSystem.eigenvalues p hp
    let A := (Q.localComponent p).padicObject (hQ p).1 (hQ p).2
    have ht := (sphericalHeckeComparison (padicField p) r A t).mp
      (hasSphericalSpectrum_padicObject Q hQ p hp)
    let j₀ := j.intertwiningMap_of_isIntertwiningMap
      (S.realization.localRepresentation p) (canonicalL2LocalAction F r p) (hi p)
    let u := S.realization.localSubspaceInclusion p (Q.localComponent p) (Q.localComponent_le_full p)
    let f := j₀.comp u
    have inj : Function.Injective f.toLinearMap :=
      hj.comp (S.realization.localSubspaceInclusion_injective p _ _)
    have mem : ∀ x, f.toLinearMap x ∈ P := by
      intro x
      rw [← hcl]
      exact (LinearMap.range j).le_topologicalClosure ⟨u x, rfl⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht.1
    obtain ⟨χ, hχ⟩ := generalLinearL2SphericalHeckeCharacter F r p P hP
      ⟨f.toLinearMap x, mem x, fun h => hx0 (inj (h.trans (map_zero _).symm)),
        (Langlands.fixedVectorsMap f (Langlands.Correspondence.sphericalSubgroup (padicField p) r)
          ⟨x, hx⟩).2⟩
    refine ⟨t, χ, ?_, hχ, standardHeckeElement_eq_of_intertwining _ P χ hχ A t ht f inj mem⟩
    rw [Fin.sum_univ_one]
    norm_num [t]
    exact (Eigenvalues.scale_one _).symm
  · obtain ⟨m, d, S, Q, hm, hmd, hS, h⟩ := residual_string hg F r P hP hc
    exact ⟨m, d, S, Q, Nat.zero_lt_of_lt hm, hmd, hS, h⟩

end Langlands.Endoscopy.Tempered
