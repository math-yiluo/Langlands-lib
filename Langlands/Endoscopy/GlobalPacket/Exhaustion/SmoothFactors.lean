import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalRange
import Langlands.Representation.Character.Basic
import Langlands.Representation.Unitary.Basic

/-! # Hilbert realizations of admissible unitarizable smooth factors -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals
open scoped Classical

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

/-- Complete an admissible smooth action, choosing the unit vector on the
prescribed fixed line when there is one. The character uses the same measure
on the smooth and Hilbert sides. -/
def SmoothFactorsStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    {V : Type w} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ), IsUnitarizable ρ →
    ∀ K : OpenSubgroup G, ∃ (R : LocalAction.{w} G) (j : V →ₗ[ℂ] R.H),
      Function.Injective j ∧ DenseRange j ∧ (∀ g x, j (ρ g x) = R.ρ g (j x)) ∧
      (∀ W : OpenSubgroup G, R.fixed W.toSubgroup = (fixedVectors ρ W.toSubgroup).map j ∧
        FiniteDimensional ℂ (R.fixed W.toSubgroup)) ∧
      (Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1 →
        R.fixed K.toSubgroup = Submodule.span ℂ {R.unit}) ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure] (f : SchwartzBruhat G),
        (∀ x, R.act μ f (j x) = j (Hecke.integratedAction μ ρ hρ.1 f x)) ∧
        IsTraceClass (R.act μ f) ∧ operatorTrace (R.act μ f) = Character.distribution μ ρ hρ f

end Langlands.Endoscopy.GlobalPacket.Exhaustion
