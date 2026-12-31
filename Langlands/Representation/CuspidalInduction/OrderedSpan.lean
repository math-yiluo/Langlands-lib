import Langlands.Representation.CuspidalInduction.Smaller
/-! The span inclusion in the last paragraph of Lemma 4.7, in the
ordered-image description of (4.2). -/
noncomputable section
namespace CuspidalInduction.Small
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
universe u k
variable {κ : Type k} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hG : InvertibleProOrder κ G) (N : S κ G)

def generated (R : Submodule κ N) : Submodule κ N :=
  Submodule.span κ {x | ∃ g : G, ∃ v ∈ R, N.representation g v = x}

theorem range_le {P Q U V : Subgroup G} (p : P ≤ U) (q : Q ≤ V) :
    SmallSpace hG N U V ≤ generated N (SmallSpace hG N P Q) := by
  let W := generated N (SmallSpace hG N P Q)
  rintro _ ⟨v,rfl⟩
  change avg hG N U (avg hG N V v) ∈ W
  rw [← avg_of_le hG N p (avg hG N V v)]
  apply (Submodule.Quotient.mk_eq_zero W).mp
  refine map_avg_const hG N U W.mkQ _ 0 ?_
  intro g _
  apply (Submodule.Quotient.mk_eq_zero W).mpr
  apply Submodule.subset_span
  exact ⟨g,_,⟨avg hG N V v,congrArg (avg hG N P) (avg_of_le' hG N q v)⟩,rfl⟩

theorem generated_le {P Q U V : Subgroup G} (p : P ≤ U) (q : Q ≤ V) :
    generated N (SmallSpace hG N U V) ≤ generated N (SmallSpace hG N P Q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,v,hv,rfl⟩
  have stab : generated N (SmallSpace hG N P Q) ≤
      (generated N (SmallSpace hG N P Q)).comap (N.representation g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,w,hw,rfl⟩
    exact Submodule.subset_span ⟨g*a,w,hw,by rw [map_mul,Module.End.mul_apply]⟩
  exact stab (range_le hG N p q hv)

end CuspidalInduction.Small
