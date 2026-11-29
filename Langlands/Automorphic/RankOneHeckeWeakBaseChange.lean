import Langlands.Automorphic.RankOneHeckeUnramifiedPresentation
import Langlands.Automorphic.RankOneHeckeRealization
import Langlands.Automorphic.RankOneDeterminantBand
import Langlands.Automorphic.Unramified.WeakBaseChangeSplitCentre
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.Automorphic.IrreducibleCentralCharacterProof

/-! # Weak base change of rank-one Hecke realizations -/

noncomputable section

namespace Langlands.Automorphic.RankOneHecke

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic ContinuousRationalFunctions Langlands.Unramified

universe u uV uW

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local instance rankOneRationalGroup (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance rankOneContinuousGroup (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance rankOneSmoothGroup (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance rankOneFormsGroup (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance rankOneStableGroup (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
local instance rankOneRealizationGroup (n : ℕ) (A : OperatorRealization F n) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

omit [CompactSpace (AdeleQuotient F)] in
private theorem rankOne_le_of_hasCentralCharacter {S T : OperatorRealization F 1}
    (hT : T.IsIrreducible) (χ : HeckeCharacter F)
    (hSχ : S.HasCentralCharacter χ) (hTχ : T.HasCentralCharacter χ) : S ≤ T := by
  intro f hf
  let f₀ : S.Space := ⟨f, hf⟩
  obtain ⟨g, x, hg⟩ := T.exists_evaluate_ne_zero hT
  have hvalue {A : OperatorRealization F 1} (hA : A.HasCentralCharacter χ)
      (k : A.Space) (y : AdelicGL F 1) :
      evaluate F 1 (A.toContinuous k) y =
        (centralIdeleCharacter F χ (AdelicGL.determinant F 1 y) : ℂ) *
          evaluate F 1 (A.toContinuous k) 1 := by
    simpa only [AdelicGL.scalar_determinant_one, mul_one] using
      A.centralCharacter_evaluate χ hA k (AdelicGL.determinant F 1 y) 1
  have hg₁ : evaluate F 1 (T.toContinuous g) 1 ≠ 0 := by
    intro h
    exact hg (by rw [hvalue hTχ g x, h, mul_zero])
  let c := evaluate F 1 (S.toContinuous f₀) 1 / evaluate F 1 (T.toContinuous g) 1
  let U : StableAutomorphicFunctions F 1 →ₗ[ℂ] ContinuousRationalFunctions F 1 :=
    (automorphicToContinuous F 1).comp (stableAutomorphicInclusion F 1).toLinearMap
  have hU : Function.Injective U := (automorphicToContinuous_injective F 1).comp
    (stableAutomorphicInclusion_injective F 1)
  have heq : f = c • g.val := by
    apply hU
    apply toContinuousMap_injective F 1
    ext y
    change evaluate F 1 (U f) y = evaluate F 1 (U (c • g.val)) y
    rw [map_smul]
    change evaluate F 1 (S.toContinuous f₀) y = c * evaluate F 1 (T.toContinuous g) y
    rw [hvalue hSχ f₀ y, hvalue hTχ g y]
    calc
      _ = (centralIdeleCharacter F χ (AdelicGL.determinant F 1 y) : ℂ) *
          (c * evaluate F 1 (T.toContinuous g) 1) := by
            rw [show c * evaluate F 1 (T.toContinuous g) 1 =
              evaluate F 1 (S.toContinuous f₀) 1 from div_mul_cancel₀ _ hg₁]
      _ = _ := mul_left_comm _ _ _
  rw [heq]
  exact T.toSubmodule.smul_mem c g.2

/-- A cuspidal rank-one realization is determined by its central character. -/
theorem isoClass_eq_cuspidal (T : CuspidalOperatorRealization F 0) (χ : HeckeCharacter F)
    (hχ : T.HasCentralCharacter χ) : T.isoClass = (cuspidal χ).isoClass := by
  have hreal : T.realization = (cuspidal χ).realization := le_antisymm
    (rankOne_le_of_hasCentralCharacter (cuspidal χ).irreducible χ hχ (cuspidal_hasCentralCharacter χ))
    (rankOne_le_of_hasCentralCharacter T.irreducible χ (cuspidal_hasCentralCharacter χ) hχ)
  apply (T.isoClass_eq_iff (cuspidal χ)).mpr
  change Nonempty (T.realization.Equivalence (cuspidal χ).realization)
  rw [hreal]
  exact ⟨Representation.Equiv.refl _⟩

/-- Norm pullback of Hecke characters gives weak base change on their actual rank-one
cuspidal realizations, including any actual upper realization with the same character. -/
def RankOneHeckeWeakBaseChangeStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (χ : HeckeCharacter F) (T : CuspidalOperatorRealization E 0),
    T.HasCentralCharacter (χ.normComp (L := E)) →
    CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
      T.isoClass (cuspidal χ).isoClass

/-- Constant presentations match on the unramified places, and determinant
multiplication transports that match through the norm. -/
theorem rankOneHeckeWeakBaseChange : RankOneHeckeWeakBaseChangeStatement.{u, uV, uW} := by
  intro F E _ _ _ _ _ _ _ χ T hχ
  rw [isoClass_eq_cuspidal T _ hχ]
  apply (CuspidalOperatorRealization.IsoClass.isWeakBaseChangeOf_isoClass_iff.{u, u, uV, uW}
    _ _).mpr
  let P := ConstantFunctions.rankOneSpectralPresentation.{u, uV} F
  let Q := ConstantFunctions.rankOneSpectralPresentation.{u, uW} E
  have hPQ : Q.spectralSystem.IsArithmeticWeakBaseChangeOf P.spectralSystem := by
    filter_upwards [P.exceptional.eventually_cofinite_notMem,
      SpectralSystem.eventually_avoidsAbove (F := F) Q.exceptional,
      eventually_ramificationIdx_eq_one F E] with v hv hq he
    refine ⟨hv, hq, fun w => he w.1 w.2, fun w => ?_⟩
    simp only [P, Q, ConstantFunctions.rankOneSpectralPresentation_eigenvalues,
      rankOneTrivialSpectrum, Eigenvalues.power_ofTuple, one_pow]
  exact ⟨presentation χ, presentation (χ.normComp (L := E)),
    P.isArithmeticWeakBaseChangeOf_heckeDeterminantTwist Q χ hPQ⟩

end Langlands.Automorphic.RankOneHecke
