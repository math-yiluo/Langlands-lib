import Langlands.BaseChange.CyclicInductionDiscreteSeriesTemperedStatement

/-!
# Statement: the contragredient of a `κ`-lift is a `κ`-lift of the contragredient

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
4.5, Proposition (c) (printed p. 149). In the setting of
`CyclicInductionDiscreteSeriesTemperedStatement`, let `π` be an irreducible admissible `κ`-lift
of an irreducible admissible representation `τ` of `GL_m(E)`. Then the smooth contragredient
`π̌` is a `κ`-lift of the smooth contragredient `τ̌`, for some intertwiner and some nonzero
constant. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe u v uV uW

/-- Henniart–Herb 4.5, Proposition (c): if an irreducible admissible representation `π` of
`GL_{md}(F)` is a `κ`-lift of an irreducible admissible representation `τ` of `GL_m(E)`, then
the smooth contragredient `π̌` is a `κ`-lift of the smooth contragredient `τ̌` (both admissible),
for some intertwiner `A'` of `π̌` and some constant `c'`. -/
def CyclicInductionKappaLiftContragredientStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W) (hτ : IsAdmissible τ)
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
      (A : Module.End ℂ V) (c : ℂ),
      τ.IsIrreducible → π.IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c →
      ∃ (hτ' : IsAdmissible (smoothContragredient τ))
        (hπ' : IsAdmissible (smoothContragredient π))
        (A' : Module.End ℂ (SmoothDual π)) (c' : ℂ),
        IsKappaLift b κ σ₀ e₀ (smoothContragredient τ) hτ' (smoothContragredient π) hπ' A' c'

end Langlands.BaseChange
