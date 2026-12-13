import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedStatement
import Langlands.Global.Factors.CuspidalPairPoleAdditiveInputs
import Langlands.Global.RankinSelberg.EqualAnalyticCharacter
import Langlands.Global.AdeleQuotientCompactProof

/-! # The standard character and its rational scale -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.Global.HeckeFunctionalEquation
open Langlands.Automorphic.CuspidalWhittaker Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal

universe u

/-- A character as in the finite Whittaker expression is a rational rescaling
of a character with the standard normalization at every complex place. -/
theorem exists_kpRankTwoWhittakerAdditiveData {K : Type u} [Field K] [NumberField K]
    [IsTotallyComplex K] {S : Finset (Langlands.Global.FinitePlace K)}
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) :
    ∃ ψ₀ : AddChar (Adeles K) Circle, Continuous ψ₀ ∧ (∃ x, ψ₀ x ≠ 1) ∧
      (∀ a : K, ψ₀ (algebraMap K (Adeles K) a) = 1) ∧
      (∀ (w : NumberField.InfinitePlace K) (x : Langlands.Global.InfiniteCompletion K w),
        ψ₀ (infiniteAdditiveInclusion K w x) = complexStandardCharacter
          (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (IsTotallyComplex.isComplex w) x)) ∧
      ∃ a : Kˣ, ψ = ψ₀.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K (Adeles K) (a : K))) := by
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  refine ⟨adelicCharacter K, continuous_adelicCharacter K, exists_adelicCharacter_ne_one K,
    adelicCharacter_algebraMap K, ?_, ?_⟩
  · intro w x
    have he := standardGlobalAdditiveCharacter_isComplexComponent K w (IsTotallyComplex.isComplex w) x
    rw [complexScaledCharacter_apply, Units.val_one, one_mul] at he
    exact he
  · have h : IsStandardAdditiveCharacter K (Circle.coeHom.compAddChar ψ) := by
      refine ⟨continuous_subtype_val.comp hψ.1, ?_, fun x => ?_, fun x => Circle.norm_coe _⟩
      · intro he
        obtain ⟨x, hx⟩ := hψ.2.2.1
        exact hx (Subtype.ext (congrArg (fun χ : AddChar (Adeles K) ℂ => χ x) he))
      · change (ψ (diagonal K x) : ℂ) = 1
        rw [hψ.2.1, Circle.coe_one]
    obtain ⟨b, hb, he⟩ := EqualAnalytic.exists_eq_standardCharacter_mul K _ h
    exact ⟨Units.mk0 b hb, AddChar.ext _ _ fun x => Subtype.ext (he x)⟩

end Langlands.KazhdanPatterson
