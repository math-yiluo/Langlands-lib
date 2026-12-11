import Langlands.Representation.Jacquet.ElementaryTraceReduction

/-!
# Proof of the ordinary elementary trace formula

`elementaryTraceStatement` proves `ElementaryTraceStatement` (Labesse 1990, Prop. 4)
from `twistedDistribution_elementaryTest_of_level` with the identity automorphism.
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

/-- **Labesse 1990, Prop. 4.** The ordinary elementary trace is the inverse Haar modulus
of `t` on `N` times the trace of `t` on the `K ∩ M`-fixed unnormalized Jacquet
coinvariants. -/
theorem elementaryTraceStatement : ElementaryTraceStatement μ ρ hρ K J N M Nbar hN hM hMN t := by
  intro hlev hopen
  let A : ρ.Equiv (ρ.comp (1 : MulAut G).toMonoidHom) := Representation.Equiv.refl ρ
  have hA1 : A.toLinearMap = 1 := rfl
  have hσJ : ∀ g, (1 : MulAut G) g ∈ J.subgroup ↔ g ∈ J.subgroup := fun _ => Iff.rfl
  have hσN : ∀ g, (1 : MulAut G) g ∈ N ↔ g ∈ N := fun _ => Iff.rfl
  have hσM : ∀ g, (1 : MulAut G) g ∈ M ↔ g ∈ M := fun _ => Iff.rfl
  have hσNbar : ∀ g, (1 : MulAut G) g ∈ Nbar ↔ g ∈ Nbar := fun _ => Iff.rfl
  obtain ⟨hfin, h⟩ := twistedDistribution_elementaryTest_of_level μ ρ hρ K J N M Nbar hN hM hMN t
    1 A 1 one_pos (by rw [pow_one, hA1]) hlev hσJ hσNbar continuous_id hσN hσM hopen
  refine ⟨hfin, ?_⟩
  have hcomap := hlev.comap_eq
  rw [hA1, twistedDistribution_one] at h
  rw [h, trace_twistedElementaryJacquetAction_one ρ N M hMN hcomap A (fun _ => rfl)]

end Langlands.Jacquet
