import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.Construction
import Langlands.Global.Adelic

/-! # The finite local Artin completion of a number field -/

noncomputable section

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

variable {K : Type*} [Field K] [NumberField K]

namespace Langlands.ClassFieldTheory.Global.Artin

/-- The valuation relation on the absolute-value model of the completion. -/
abbrev completionValuativeRel (v : Langlands.Global.FinitePlace K) :
    ValuativeRel (HeightOneSpectrum.adicAbv K v).Completion :=
  finitePlaceLocalArtinCompletionValuativeRel v

attribute [local instance] completionValuativeRel

theorem completionLocalField (v : Langlands.Global.FinitePlace K) :
    IsNonarchimedeanLocalField (HeightOneSpectrum.adicAbv K v).Completion :=
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField v

end Langlands.ClassFieldTheory.Global.Artin

namespace Langlands.KTheory

/-- The local Artin input of the principal idèle component of `a` at `v` is the image
of `a` in the completion for the adic absolute value. -/
theorem finitePlaceLocalArtinInput_units_map_algebraMap (v : HeightOneSpectrum (𝓞 K))
    (a : Kˣ) :
    finitePlaceLocalArtinInput v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom a) =
      Units.map (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion).toMonoidHom a := by
  change (finitePlaceCompletionUnitsContinuousMulEquiv v).symm _ = _
  rw [ContinuousMulEquiv.symm_apply_eq]
  apply Units.ext
  change algebraMap K (v.adicCompletion K) (a : K) =
    finitePlaceCompletionRingHom v
      (((WithAbs.equiv (HeightOneSpectrum.adicAbv K v)).symm (a : K) :
        WithAbs _) : (HeightOneSpectrum.adicAbv K v).Completion)
  rw [finitePlaceCompletionRingHom_coe, finitePlaceCompletionBaseMap_apply,
    RingEquiv.apply_symm_apply, FinitePlace.embedding_apply,
    HeightOneSpectrum.algebraMap_adicCompletion]
  rfl

end Langlands.KTheory
