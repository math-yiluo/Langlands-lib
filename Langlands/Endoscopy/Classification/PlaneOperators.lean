import Langlands.Endoscopy.Classification.PlaneAbsorption
import Langlands.Endoscopy.Classification.ReorderedOperators

/-! # Operator comparison for absorption of a split plane -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open CoTempered Packet Presentation
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} {b : B.C.Block}

private theorem slot_mem (x : Key K) (i : (B.P x).I) : (B.P x).block i ∈ (B.P x).blocks :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)))))

theorem PlanePair.label (h : B.PlanePair x b) (i : (B.P x).I) : (B.P x).block i = b := by
  have e := slot_mem (B := B) x i
  simpa [h.2.2.2] using e

/-- At a retained pair there is at most one nonzero class. -/
theorem PlanePair.classes (h : B.PlanePair x b) (u : (B.P x).family.Full) :
    u = 0 ∨ ∃ j, u = (B.P x).family.gen j := by
  obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective u
  by_cases hi : Nonempty (B.P x).I
  · obtain ⟨j⟩ := hi
    have sum : (∑ i, s i • e i) = s := by funext k; simp [Finset.sum_apply,e]
    have eq : (B.P x).family.centralRelations.mkQ s = (∑ i, s i) • (B.P x).family.gen j := by
      conv_lhs => rw [← sum,map_sum]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg (s i • ·) ((B.P x).family.gen_eq ((h.label i).trans (h.label j).symm))
    rw [eq]
    have bit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases bit (∑ i, s i) with e | e
    · exact .inl (by rw [e,zero_smul])
    exact .inr ⟨j,by rw [e,one_smul]⟩
  have e : s = 0 := funext fun k => (hi ⟨k⟩).elim
  exact .inl (by rw [e,map_zero])

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {q p : B.Presentation x}

/-- A resolution from the plane presentation `q` to the presentation `p` with an
extra GL label. Keep the flip comparison for old labels separate from the new sign. -/
structure PlaneOperators (E : R.OccurrenceResolution q p) (b : B.C.Block) : Prop where
  old : ∀ i j, p.gl j = q.gl i → E.Carries (q.reflGen i) (p.reflGen j)
  extra : ∀ j, p.gl j = b → ∀ (i : (B.P q.residual).I) k t w,
    R.pairedOp p ((B.packet p.residual).toSupport t) (p.reflGen j) (E.forward k t w) =
      B.sign q.residual k (e i) • E.forward k t w

open private Reordering.reflection from Langlands.Endoscopy.Classification.ReorderedOperators

variable {E : R.OccurrenceResolution q p}

theorem PlaneOperators.generators
    (A : PlaneOperators.{u,v,w,i,g,r,o,a} (R := R) (p := p) (q := q) E b)
    (hb : B.PlanePair q.residual b)
    (he : p.glList = q.glList + {b}) (H : StandardRange B)
    (sw : R.BlockSwaps q) (lq : R.ActionLaws q) (lp : R.ActionLaws p) : E.OnGenerators := by
  have pos (c : B.C.Block) (hc : c ∈ q.glList + {b}) : ∃ j, p.gl j = c := by
    rw [← he] at hc
    obtain ⟨j,_,e⟩ := Multiset.mem_map.mp hc
    exact ⟨j,e⟩
  have unit (u) (h : q.componentHom u = 1) (eq : ∀ c, R.pairedOp q c u = 1) :
      ∃ v, p.componentHom v = q.componentHom u ∧ E.Carries u v := by
    refine ⟨1,by rw [map_one,h],?_⟩
    intro k j w
    have r := pairedOp_one (lp.unit ((B.packet p.residual).toSupport j)) (lp.extension _)
    exact (congrArg (E.forward k j)
      (LinearMap.congr_fun (eq ((B.packet q.residual).toSupport k)) w)).trans
      (LinearMap.congr_fun r (E.forward k j w)).symm
  rintro _ ((⟨u,rfl⟩ | ⟨σ,rfl⟩) | ⟨i,rfl⟩)
  · rcases hb.classes u.toAdd with hz | ⟨i,hi⟩
    · have eu : u = 1 := congrArg Multiplicative.ofAdd hz
      rw [eu,map_one]
      exact unit 1 (map_one _) (fun c => pairedOp_one (lq.unit c) (lq.extension c))
    have eu : u = Multiplicative.ofAdd ((B.P q.residual).family.gen i) :=
      congrArg Multiplicative.ofAdd hi
    obtain ⟨j,hj⟩ := pos b (by simp)
    have good : B.C.goodType (B.P x).group (p.gl j) := by
      rw [hj,← hb.label i]
      exact (H.sign x q.residual ⟨q.same,_,q.balance⟩ _).mpr ((B.P q.residual).good i)
    rw [eu]
    refine ⟨p.reflGen j,?_,?_⟩
    · rw [p.componentHom_refl_good j good,q.componentHom_residual]
      change _ = Multiplicative.ofAdd (q.blockInclusion.inclusion ((B.P q.residual).family.gen i))
      rw [q.blockInclusion.inclusion_gen]
      exact congrArg Multiplicative.ofAdd ((B.P x).family.gen_eq
        (((p.inserts ⟨j,good⟩ false).trans hj).trans ((q.keeps i).trans (hb.label i)).symm))
    intro k t w
    exact (congrArg (E.forward k t) (lq.residual k (e i) w)).trans
      ((map_smul (E.forward k t) _ w).trans
        (PlaneOperators.extra.{u,v,w,i,g,r,o,a} (R := R) (p := p) (q := q)
          (E := E) (b := b) A j hj i k t w).symm)
  · exact unit _ (q.componentHom_perm σ) (fun c => sw.permutation lq c σ)
  obtain ⟨j,hj⟩ := pos (q.gl i) (Multiset.mem_add.mpr
    (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))))
  exact ⟨p.reflGen j,Reordering.reflection hj,PlaneOperators.old.{u,v,w,i,g,r,o,a}
    (R := R) (p := p) (q := q) (E := E) (b := b) A i j hj⟩

theorem TraceLift.reverse (t : R.TraceLift q p) (d : R.Descent p) : R.TraceLift p q := by
  intro u
  obtain ⟨v,hv⟩ := q.word_lifts ((B.P x).family.centralRelations.mkQ (p.component u))
  have e : q.componentHom (q.word v) = p.componentHom (p.word u) := by
    rw [q.componentHom_word,p.componentHom_word,hv]
  exact ⟨v,e,fun f => (t.compare d v u e.symm f).symm⟩

theorem PlaneOperators.lifts
    (A : PlaneOperators.{u,v,w,i,g,r,o,a} (R := R) (p := p) (q := q) E b)
    (hb : B.PlanePair q.residual b)
    (he : p.glList = q.glList + {b}) (zero : p.residual.G = Index.splitEven 0)
    (H : StandardRange B) (sq : R.BlockSwaps q) (sp : R.BlockSwaps p)
    (lq : R.ActionLaws q) (lp : R.ActionLaws p)
    (bad : ∀ j, ¬ B.C.goodType (B.P x).group (p.gl j) → ∀ c, R.pairedOp p c (p.reflGen j) = 1) :
    R.TraceLift q p ∧ R.TraceLift p q := by
  have t := TraceLift.of_generators E (PlaneOperators.generators.{u,v,w,i,g,r,o,a}
    (R := R) (p := p) (q := q) (E := E) (b := b) A hb he H sq lq lp) lq lp
  have h : R.ReflectionScalars p := by
    refine ⟨bad,?_⟩
    intro j hj i
    have e := blocks_eq_zero_of_dimension_eq_zero (B := B) (B.P p.residual).blocks
      (by rw [B.degree,zero]; rfl)
    have hm := slot_mem (B := B) p.residual i
    simp [e] at hm
  exact ⟨t,t.reverse (h.descent_of_swaps sp lp)⟩

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
