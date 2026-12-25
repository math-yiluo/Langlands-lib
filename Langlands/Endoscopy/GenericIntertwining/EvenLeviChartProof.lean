import Langlands.Endoscopy.GenericIntertwining.EvenLeviChart

/-! # Passage from the inducing data to chart intervals -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (wingAxis)
open scoped Langlands.PadicField.CanonicalLocalField Classical

universe u uP uA v w i g r o a y z q

namespace EvenBlocks

variable {m : ℕ} {E : Type u} [Field E] {d : Eˣ} {s : StandardFlag m d}

theorem chart_widen (hw : s.wing = none) (h : ¬ (s.cuts.last = m ∧ IsSquare d.val)) :
    Even.chartCuts s = s.cuts.widen := by
  have hn : ¬ (IsSquare d.val ∧ s.cuts.last = m) := fun e => h e.symm
  simp [Even.chartCuts, hw, hn]

theorem chart_wing (c : Cuts m) (w : {w : E // w ^ 2 = d.val}) :
    Even.chartCuts (⟨c,some w⟩ : StandardFlag m d) = c.finish := by
  simp [Even.chartCuts]

theorem axis_none {K : Type q} [Field K] [Algebra E K] (hw : s.wing = none)
    (ρ : K) (i : Fin (m+1)) : wingAxis s ρ i = axis i := by
  simp [wingAxis,Even.Turned,hw]

theorem old_start (c : Cuts m) (k : c.ends) :
    c.finish.start ⟨k.val,Finset.mem_insert_of_mem k.property⟩ = c.start k := by
  have h : ¬ m+1 < k.val := by have := (c.bounds k.val k.property).2; omega
  simp [Cuts.start,Cuts.finish,Finset.filter_insert,h]

theorem new_start (c : Cuts m) :
    c.finish.start ⟨m+1,Finset.mem_insert_self _ _⟩ = c.last := by
  have he : c.ends.filter (· < m+1) = c.ends :=
    Finset.filter_eq_self.mpr fun i hi => Nat.lt_succ_of_le (c.bounds i hi).2
  simp only [Cuts.start,Cuts.finish,Finset.filter_insert,lt_self_iff_false,↓reduceIte,he,Cuts.last]

private theorem finish_intervals (c : Cuts m) (hl : c.last = m)
    (P : Fin (m+1) → ℕ → Prop)
    (h : ∀ (k : c.ends) (i : Fin (m+1)), c.start k ≤ i.val → i.val < k.val → P i (c.width k))
    (hnew : P (Fin.last m) 1) :
    ∀ (k : c.finish.ends) (i : Fin (m+1)), c.finish.start k ≤ i.val → i.val < k.val →
      P i (c.finish.width k) := by
  rintro ⟨k,hk⟩ i hi hj
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · rw [new_start,hl] at hi
    have he : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    rw [Cuts.width,new_start,hl,he]
    simpa using hnew
  · let j : c.ends := ⟨k,hk'⟩
    rw [old_start c j] at hi
    rw [Cuts.width,old_start c j]
    exact h j i hi hj

end EvenBlocks

open EvenBlocks in
theorem evenLeviChart : EvenLeviChartStatement.{u,uP,uA,v,w,i,g,r,o,a,y,z,q} := by
  intro p hp F m d K hK h0 hA ρ cGL X
  refine ⟨?_,?_,?_,?_⟩
  · intro s L η ψ e V vA vM π W wA wM τ U uA uM σ h
    obtain ⟨hw,hn,_,hη,hgl,⟨φ₀,hx,φ,hφ,he⟩,_⟩ := h
    unfold ChartData
    dsimp only
    rw [chart_widen hw (fun h => hn h.1 h.2)]
    refine ⟨?_,.inr ⟨m - s.cuts.last,η,?_,hη,ψ,φ₀,φ,hx,hφ,he⟩⟩
    · intro k i hi hj
      rw [axis_none hw]
      obtain ⟨A,B,hA,hB,_,hd,_⟩ := hgl k i hi hj
      exact ⟨A,B,hA,hB,hd⟩
    · rw [Cuts.last_widen,Nat.add_sub_of_le (SplitBC.last_le _)]
  · intro s L η ψ e V vA vM π W wA wM τ U uA uM σ h
    obtain ⟨hw,_,hη,hgl,⟨φ₀,hx,hplane,φ,hφ,he⟩,_⟩ := h
    unfold ChartData
    dsimp only
    by_cases hm : s.cuts.last = m ∧ IsSquare d.val
    · have hc : Even.chartCuts s = s.cuts.finish := ite_eq_left (.inr hm.symm)
      obtain ⟨hz,A,B,hA,hB,hd,_⟩ := hplane hm.1 hm.2
      rw [hc]
      refine ⟨?_,.inl ⟨Cuts.last_finish _,hz⟩⟩
      apply finish_intervals s.cuts hm.1 (fun i n =>
        ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) n,
          X (restrict (Even.level s ρ) (wingAxis s ρ i)) = ⟨_,φ⟩ ∧
          X (restrict (Even.level s ρ) (-wingAxis s ρ i)) = ⟨_,φ'⟩ ∧
          lClassOf φ' = lClassOf (dualL φ))
      · intro k i hi hj
        rw [axis_none hw]
        obtain ⟨D,D',hD,hD',_,hdual,_⟩ := hgl k i hi hj
        exact ⟨D,D',hD,hD',hdual⟩
      · rw [axis_none hw]
        exact ⟨A,B,hA,hB,hd⟩
    · rw [chart_widen hw hm]
      refine ⟨?_,.inr ⟨m - s.cuts.last,η,?_,hη,ψ,φ₀,φ,hx hm,hφ,he⟩⟩
      · intro k i hi hj
        rw [axis_none hw]
        obtain ⟨A,B,hA,hB,_,hd,_⟩ := hgl k i hi hj
        exact ⟨A,B,hA,hB,hd⟩
      · rw [Cuts.last_widen,Nat.add_sub_of_le (SplitBC.last_le _)]
  · intro c w V vA vM π W wA wM τ h
    obtain ⟨_,hgl,hz⟩ := h
    unfold ChartData
    dsimp only
    rw [chart_wing]
    refine ⟨?_,.inl ⟨Cuts.last_finish _,hz⟩⟩
    intro k i hi hj
    obtain ⟨A,B,hA,hB,_,hd,_⟩ := hgl k i hi hj
    exact ⟨A,B,hA,hB,hd⟩
  · intro c w V vA vM π W wA wM τ h
    obtain ⟨_,_,hgl,hz⟩ := h
    unfold ChartData
    dsimp only
    rw [chart_wing]
    refine ⟨?_,.inl ⟨Cuts.last_finish _,hz⟩⟩
    intro k i hi hj
    obtain ⟨A,B,hA,hB,_,hd,_⟩ := hgl k i hi hj
    exact ⟨A,B,hA,hB,hd⟩

end Langlands.Endoscopy.GenericIntertwining
