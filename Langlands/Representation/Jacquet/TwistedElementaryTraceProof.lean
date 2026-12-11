import Langlands.Representation.Jacquet.ElementaryTraceReduction

/-!
# Proof of the twisted elementary trace formula

`twistedElementaryTraceStatement` proves `TwistedElementaryTraceStatement` (the twisted
form of Labesse 1990, Prop. 4) from `twistedDistribution_elementaryTest_of_level`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Jacquet

open BaseChange MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
  (K J : Shimura.CompactOpenLevel G) (N M Nbar : Subgroup G) (hN : IsClosed (N : Set G))
  (hM : IsClosed (M : Set G)) (hMN : M ≤ Subgroup.normalizer (N : Set G))
  (t : Subgroup.center M)

/-- **Twisted form of Labesse 1990, Prop. 4.** The twisted elementary trace on the
generator component is the inverse Haar modulus of `t` on `N` times the trace of the
twisted elementary Jacquet operator on the `K ∩ M`-fixed unnormalized Jacquet
coinvariants. -/
theorem twistedElementaryTraceStatement (l : ℕ) (σ : MulAut G)
    (A : ρ.Equiv (ρ.comp σ.toMonoidHom)) :
    TwistedElementaryTraceStatement μ ρ hρ K J N M Nbar hN hM hMN t l σ A := by
  intro hl _ hAl hlev hσJ hσNbar hσ hσN hσM hσK hopen
  obtain ⟨hfin, h⟩ := twistedDistribution_elementaryTest_of_level μ ρ hρ K J N M Nbar hN hM hMN t
    σ A l hl hAl hlev hσJ hσNbar hσ hσN hσM hopen
  refine ⟨hfin, ?_⟩
  have hcomap := hlev.comap_eq
  rw [h, trace_twistedElementaryJacquetAction_congr ρ N M hMN hcomap.symm A hσN hσM hσJ hσK t]

end Langlands.Jacquet
