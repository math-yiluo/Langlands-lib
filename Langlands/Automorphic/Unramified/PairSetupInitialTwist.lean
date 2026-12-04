import Langlands.Automorphic.AssociatedGammaPreservation
import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement
import Langlands.Global.Factors.CuspidalArchimedeanParameterExistenceProof

/-! # Putting an initial determinant twist in the cuspidal pair setup -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uE uP uQ uJ uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Filter Automorphic Correspondence CompletionPadic
open Langlands.Global.AdelicFunctoriality Langlands.Global.FunctionalEquationComparison

namespace AutomorphicTwistSetup

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
variable {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)} {r t : ℕ}

/-- Use the actual determinant twist of the first cuspidal realization and the inverse
    twist of its contragredient as the first members of the two pairs. -/
def initialTwist (D : AutomorphicTwistSetup.{uF, uP} ψ r t) (η : HeckeCharacter F) :
    AutomorphicTwistSetup.{uF, uP} ψ r t := by
  let T := D.T.heckeDeterminantTwist η
  let Td := D.Td.heckeDeterminantTwist η⁻¹
  have hT := cuspidalArchimedeanParameterExistence F r T
  have hTd := cuspidalArchimedeanParameterExistence F r Td
  exact {
    D with
    T := T
    Td := Td
    hTd := OperatorRealization.IsContragredientOf.heckeDeterminantTwist_inv D.hTd η
    P := D.P.heckeDeterminantTwist η
    Pd := D.Pd.heckeDeterminantTwist η⁻¹
    h := D.P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents η D.h
    hd := D.Pd.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents η⁻¹ D.hd
    dR := fun v => (hT.1 v).choose
    dR_spec := fun v => (hT.1 v).choose_spec
    dRd := fun v => (hTd.1 v).choose
    dRd_spec := fun v => (hTd.1 v).choose_spec
    dC := fun v => (hT.2 v).choose
    dC_spec := fun v => (hT.2 v).choose_spec
    dCd := fun v => (hTd.2 v).choose
    dCd_spec := fun v => (hTd.2 v).choose_spec }

private theorem localClass_of_trivialTwist {a : ℕ} {S : CuspidalOperatorRealization F a}
    (P : CuspidalSpectralPresentation.{uF, uP} S) (hP : HasIrreducibleAdmissibleComponents P)
    (χ : HeckeCharacter F) (v : FinitePlace F) (hχ : χ.finiteComponent v = 1) :
    localClass (P.heckeDeterminantTwist χ)
      (P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hP) v = localClass P hP v := by
  let hQ := P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hP
  have h := P.isCharacterTwist_heckeDeterminantTwist_padicClass χ v
    (hP v).1 (hP v).2 (hQ v).1 (hQ v).2
  have hOne : quasicharacterBase v (χ.finiteComponent v) = 1 := by rw [hχ]; rfl
  rw [hOne] at h
  exact h.unique (isCharacterTwist_one _)

set_option maxHeartbeats 1500000 in
/-- At every finite place the factors computed from the actual twisted pair at the trivial
    character agree with those of the original pair at the initial character. -/
theorem localFactors_initialTwist_one (D : AutomorphicTwistSetup.{uF, uP} ψ r t)
    (η : HeckeCharacter F) (v : FinitePlace F) :
    (D.initialTwist η).localFactors 1 (.inr v) = D.localFactors η (.inr v) := by
  let Dη := D.initialTwist η
  have hOne := HeckeCharacter.finiteComponent_one (F := F) v
  have hInv : ((1 : HeckeCharacter F)⁻¹).finiteComponent v = 1 := by
    simpa only [inv_one (G := HeckeCharacter F)] using hOne
  obtain ⟨hl, hld, he⟩ := Dη.finiteData_specs 1 v
  rw [localClass_of_trivialTwist Dη.P Dη.h 1 v hOne] at hl he
  rw [localClass_of_trivialTwist Dη.Pd Dη.hd 1⁻¹ v hInv] at hld
  obtain ⟨hL, hLd, hE⟩ := D.finiteData_specs η v
  have hData : Dη.finiteData 1 v = D.finiteData η v :=
    Prod.ext (hl.unique hL) (Prod.ext (hld.unique hLd) (he.unique hE))
  exact congrArg (pairDataFactors (residueCardinality v)) hData

end AutomorphicTwistSetup

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
variable {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I]
variable {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)}
variable {r t : J → ℕ} {m n : I → ℕ}

/-- Moving the initial lower characters into the actual pair setups preserves the
    cofinite matching of the two families. -/
theorem CofiniteSphericalPairRankFamilyMatching.initialTwist
    {D : (j : J) → AutomorphicTwistSetup.{uF, uP} ψ (r j) (t j)}
    {η : J → HeckeCharacter F} {U : (i : I) → AutomorphicTwistSetup.{uE, uQ} ψE (m i) (n i)}
    (h : CofiniteSphericalPairRankFamilyMatching D η U) :
    CofiniteSphericalPairRankFamilyMatching (fun j => (D j).initialTwist (η j)) (fun _ => 1) U := by
  let Dη (j : J) := (D j).initialTwist (η j)
  have hs (j : J) : ∀ᶠ v : FinitePlace F in cofinite, (Dη j).SphericalAt v :=
    (Dη j).P.exceptional.eventually_cofinite_notMem.and
      ((Dη j).P'.exceptional.eventually_cofinite_notMem.and
        ((Dη j).Pd.exceptional.eventually_cofinite_notMem.and
          (Dη j).Pd'.exceptional.eventually_cofinite_notMem))
  filter_upwards [h, Filter.eventually_all.mpr hs] with v hv hD
  refine ⟨hD, hv.2.1, hv.2.2.1, fun z => ?_⟩
  simpa only [AutomorphicTwistSetup.localFactors_initialTwist_one] using hv.2.2.2 z

end Langlands.Global.CuspidalPairFunctionalEquation
