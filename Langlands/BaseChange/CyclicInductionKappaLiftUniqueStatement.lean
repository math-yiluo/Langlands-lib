import Langlands.BaseChange.KappaLift
import Langlands.ClassFieldTheory.Local.Norms
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: uniqueness of `κ`-lifts

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
3.11, Corollary (printed p. 146): if an irreducible admissible representation of `GL_m(E)` has a
`κ`-lift, this `κ`-lift is unique. In the setting of `CyclicInductionDiscreteSeriesLiftStatement`
(a cyclic extension `E/F` of degree `d` of nonarchimedean local fields of characteristic zero,
`κ` with kernel the norm group, the basis `b` and the element `e₀` defining the transfer factor),
two irreducible admissible representations `π`, `π'` of `GL_{md}(F)` that are `κ`-lifts
(`IsKappaLift`) of the same irreducible admissible `τ`, with any intertwiners and constants, are
isomorphic. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe u v uV uV' uW

/-- Henniart–Herb 3.11, Corollary: two irreducible admissible `κ`-lifts `π`, `π'` of the same
irreducible admissible representation `τ` of `GL_m(E)`, for the transfer factor defined by `e₀`,
are isomorphic. The intertwiners `A`, `A'` and the constants `c`, `c'` are arbitrary. -/
def CyclicInductionKappaLiftUniqueStatement : Prop :=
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
      (A : Module.End ℂ V) (c : ℂ)
      (V' : Type uV') [AddCommGroup V'] [Module ℂ V']
      (π' : Representation ℂ (GeneralLinear (m * d) F) V') (hπ' : IsAdmissible π')
      (A' : Module.End ℂ V') (c' : ℂ),
      τ.IsIrreducible → π.IsIrreducible → π'.IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c → IsKappaLift b κ σ₀ e₀ τ hτ π' hπ' A' c' →
      Nonempty (π.Equiv π')

end Langlands.BaseChange
