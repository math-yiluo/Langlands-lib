import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.LocalField.LocalFieldData
import Langlands.Representation.Smooth.Definitions

/-! # Support of Whittaker coefficients on the covered torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

/-- The support bound of Kazhdan–Patterson I.4.1(a) for a smooth vector of a
    representation of the cover. The same positive bound works for every simple
    root of the projected diagonal. -/
def KPWhittakerTorusSupportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ),
    (primitiveRoots n F).Nonempty →
    ∀ (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
      (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0),
      letI := D.topology
      ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ σ.Extension V)
        (x : V), IsSmoothVector ρ x →
        ∀ (ψ : UnitaryAdditiveCharacter F) (ℓ : Module.Dual ℂ V),
          ℓ ∈ kpWhittakerFunctionals σ D hn ψ ρ →
          ∃ C : ℝ, 0 < C ∧
            ∀ (h : σ.Extension) (t : Fin (r + 1) → Fˣ), projection σ h = diagonalUnits t →
              (∃ i : Fin r, C < (LocalFieldData.ofInstances F).normalizedAbs
                ((t i.castSucc : F) / (t i.succ : F))) →
              ℓ (ρ h x) = 0

end Langlands.KazhdanPatterson
