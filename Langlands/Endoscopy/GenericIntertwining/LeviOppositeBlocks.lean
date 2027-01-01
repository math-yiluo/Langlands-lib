import Langlands.Endoscopy.GenericIntertwining.TemperedOppositeBlocks
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter
import Langlands.Endoscopy.GenericIntertwining.EvenBlockGeometryProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrencesProof
import Langlands.Endoscopy.GenericIntertwining.UnitaryStandardTorusProof

/-! # Opposite standard weights of tempered classical Levi parameters -/

noncomputable section
namespace Langlands.Endoscopy
open _root_.Langlands.Endoscopy.Classification Parameter GenericIntertwining GenericIntertwining.ClassicalWeight
open ClassicalTits Langlands.Correspondence Langlands.Weil.Local
open GenericIntertwining.ArthurNormalization ArthurNormalization.TemperedOppositeBlocks
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Classical Langlands.PadicField.CanonicalLocalField

universe u u' uP uA v w i g r o a y z q

namespace SplitBC
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

theorem IsTemperedLeviParameter.oppositeBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {b : Family}
    {n : ℕ} {c : EvenOrthogonal.Cuts n} {cGL : FullMap.{u, uP, uA} F}
    {L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)}
    {ψ : (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Param}
    {e : ((L.table (b.index (n - c.last)).extension).group
      ((b.index (n - c.last)).key ψ)).X ≃ₜ* points b (n - c.last) F.Carrier}
    {X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d}
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (standardParabolic (b := b) F c).M V}
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k)}
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ (points b (n - c.last) F.Carrier) U}
    (h : IsTemperedLeviParameter F b c cGL L ψ e X π τ σ) :
    TemperedOppositeBlocks (BC.level b c) X (fun _ => dualL) := by
  apply of_axes
  · obtain ⟨φ₀,h₀,φ,hφ,he⟩ := h.2.2.1
    rw [h₀]
    apply of_occurrence hφ
    intro w
    obtain ⟨v,rfl⟩ := (baseWeilEquiv F).surjective w
    cases b <;> exact ⟨v,he v 1⟩
  intro j χ hn
  have hj : CentralBlocks.coord (BC.level b c) j ≠ 0 := by
    intro hzero
    apply hn
    funext x
    change (if x ∈ (BC.level b c).splitCenter then dotProduct (axis j) x else 0) = 0
    split
    · rename_i hx
      simp only [axis, single_dotProduct, one_mul]
      exact congrFun hzero ⟨x,hx⟩
    · rfl
  obtain ⟨k,hk⟩ := GLBlocks.inside_of_nonzero hj
  obtain ⟨A,B,ha,hb,ht,hd,_⟩ := h.2.1 k j hk.1 hk.2
  rw [map_neg] at hb
  exact ordinary ha hb ht hd

end SplitBC

namespace EvenOrthogonal.MatrixModel
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open ClassicalTits.Even (fullPoints fullM)

private theorem block_slot {F : Type u} [Field F] {K : Type q} [Field K] [Algebra F K]
    {m : ℕ} {d : Fˣ} {s : StandardFlag m d} {ρ : K} {j : Fin (m + 1)}
    (hw : s.wing = none) (hn : restrict (Even.level s ρ) (axis j) ≠ 0)
    (he : ¬ (s.cuts.last = m ∧ IsSquare d.val) ∨ j.val < m) :
    ∃ k : s.cuts.ends, s.cuts.start k ≤ j.val ∧ j.val < k.val := by
  have hj : j.val < s.cuts.last := by
    by_cases h : s.cuts.last = m ∧ IsSquare d.val
    · rw [h.1]
      exact he.resolve_left (not_not.mpr h)
    apply lt_of_not_ge
    intro hl
    apply hn
    apply (EvenBlocks.axis_zero s ρ j).2.mpr
    have h' : ¬ (IsSquare d.val ∧ s.cuts.last = m) := fun h₁ => h h₁.symm
    simpa [Even.chartCuts, hw, h', Cuts.last_widen] using hl
  obtain ⟨k,hk⟩ := BC.Intervals.locate s.cuts ⟨j.val, hj.trans_le (SplitBC.last_le _)⟩ hj
  exact ⟨k,hk⟩

theorem IsTemperedBlockLeviParameter.oppositeBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : F.Carrierˣ} {s : StandardFlag m d} {K : Type q} [Field K] [CharZero K]
    [Algebra F.Carrier K] {ρ : K} {cGL : FullMap.{u, uP, uA} F}
    {L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)}
    {η : Option (Quadratic (localWeilGroup F))}
    {ψ : (evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).Param}
    {e : ((L.table (evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).key ψ)).identity.toSubgroup ≃ₜ*
      points (m - s.cuts.last) d}
    {X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n}
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (standardParabolic F s).M V}
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k)}
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ (points (m - s.cuts.last) d) U}
    (h : IsTemperedBlockLeviParameter F s ρ cGL L η ψ e X π τ σ) :
    TemperedOppositeBlocks (Even.level s ρ) X (fun _ => dualL) := by
  obtain ⟨hw,hs,_,_,hgl,⟨φ₀,h₀,φ,hφ,he⟩,_⟩ := h
  apply of_axes
  · rw [h₀]
    apply of_occurrence hφ
    intro w
    obtain ⟨v,rfl⟩ := (baseWeilEquiv F).surjective w
    exact ⟨v, he v 1⟩
  intro j χ hn
  obtain ⟨k,hl,hr⟩ := block_slot hw hn (.inl (fun h => hs h.1 h.2))
  obtain ⟨A,B,ha,hb,ht,hd,_⟩ := hgl k j hl hr
  rw [map_neg] at hb
  exact ordinary ha hb ht hd

theorem IsTemperedFullBlockLeviParameter.oppositeBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : F.Carrierˣ} {s : StandardFlag m d} {K : Type q} [Field K] [CharZero K]
    [Algebra F.Carrier K] {ρ : K} {cGL : FullMap.{u, uP, uA} F}
    {L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)}
    {η : Option (Quadratic (localWeilGroup F))}
    {ψ : (evenIndex (m - s.cuts.last) η :
      Classification.Index (Quadratic (localWeilGroup F))).Param}
    {e : ((L.table (evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((evenIndex (m - s.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).key ψ)).X ≃ₜ*
      fullPoints (m - s.cuts.last) d}
    {X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n}
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (fullM s) V}
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k)}
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ (fullPoints (m - s.cuts.last) d) U}
    (h : IsTemperedFullBlockLeviParameter F s ρ cGL L η ψ e X π τ σ) :
    TemperedOppositeBlocks (Even.fullLevel s ρ) X (fun _ => dualL) := by
  obtain ⟨hw,_,_,hgl,⟨φ₀,h₀,hplane,φ,hφ,he⟩,_⟩ := h
  have ht : TemperedL φ₀ := by
    apply of_occurrence hφ
    intro w
    obtain ⟨v,rfl⟩ := (baseWeilEquiv F).surjective w
    exact ⟨v, he v 1⟩
  apply of_axes
  · by_cases hs : s.cuts.last = m ∧ IsSquare d.val
    · exact of_zero _ (hplane hs.1 hs.2).1
    rw [h₀ hs]
    exact ht
  intro j χ hn
  by_cases hs : (s.cuts.last = m ∧ IsSquare d.val) ∧ j = Fin.last m
  · obtain ⟨⟨hl,hd⟩,rfl⟩ := hs
    obtain ⟨A,B,ha,hb,hc,hb'⟩ := (hplane hl hd).2
    rw [map_neg] at hb
    exact ordinary ha hb (of_left ht hb') hc
  have hj : ¬ (s.cuts.last = m ∧ IsSquare d.val) ∨ j.val < m := by
    refine or_iff_not_imp_left.mpr fun h => ?_
    have hne : j.val ≠ m := fun hj => hs ⟨not_not.mp h, Fin.ext hj⟩
    omega
  obtain ⟨k,hl,hr⟩ := block_slot (ρ := ρ) (j := j) hw hn hj
  obtain ⟨A,B,ha,hb,ht',hd,_⟩ := hgl k j hl hr
  rw [map_neg] at hb
  exact ordinary ha hb ht' hd

theorem IsTemperedWingLeviParameter.oppositeBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : F.Carrierˣ} {c : Cuts m} {r : {r : F.Carrier // r ^ 2 = d.val}} {K : Type q} [Field K]
    [CharZero K] [Algebra F.Carrier K] {ρ : K} {cGL : FullMap.{u, uP, uA} F}
    {X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n}
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M V}
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)}
    (h : IsTemperedWingLeviParameter F c r ρ cGL X π τ) :
    TemperedOppositeBlocks (Even.level (⟨c, some r⟩ : StandardFlag m d) ρ) X (fun _ => dualL) := by
  obtain ⟨_,hgl,hz⟩ := h
  apply of_axes (of_zero _ hz)
  intro j χ _
  obtain ⟨k,hk⟩ := BC.Intervals.locate c.finish j (by rw [Cuts.last_finish]; exact j.isLt)
  obtain ⟨A,B,ha,hb,ht,hd,_⟩ := hgl k j hk.1 hk.2
  rw [map_neg] at hb
  have hh := ordinary ha hb ht hd
  unfold wingAxis at hh
  split at hh
  · rw [map_neg, neg_neg] at hh
    exact hh.symm
  · exact hh

theorem IsTemperedFullWingLeviParameter.oppositeBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ}
    {d : F.Carrierˣ} {c : Cuts m} {r : {r : F.Carrier // r ^ 2 = d.val}} {K : Type q} [Field K]
    [CharZero K] [Algebra F.Carrier K] {ρ : K} {cGL : FullMap.{u, uP, uA} F}
    {X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n}
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (fullM (⟨c, some r⟩ : StandardFlag m d)) V}
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)}
    (h : IsTemperedFullWingLeviParameter F c r ρ cGL X π τ) :
    TemperedOppositeBlocks (Even.fullLevel (⟨c, some r⟩ : StandardFlag m d) ρ) X (fun _ => dualL) := by
  obtain ⟨_,_,hgl,hz⟩ := h
  apply of_axes (of_zero _ hz)
  intro j χ _
  obtain ⟨k,hk⟩ := BC.Intervals.locate c.finish j (by rw [Cuts.last_finish]; exact j.isLt)
  obtain ⟨A,B,ha,hb,ht,hd,_⟩ := hgl k j hk.1 hk.2
  rw [map_neg] at hb
  have hh := ordinary ha hb ht hd
  unfold wingAxis at hh
  split at hh
  · rw [map_neg, neg_neg] at hh
    exact hh.symm
  · exact hh

end EvenOrthogonal.MatrixModel

namespace QuasiSplitUnitary
open scoped Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
attribute [local instance] intermediateAlgebra

theorem IsTemperedLeviParameter.oppositeBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : PadicField.{u'} p} [Algebra F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier]
    {E' : Extension F} {κ : E'.field ≃ₐ[Padic p] E.Carrier}
    {b : SplitBC.Family} {n : ℕ} {c : EvenOrthogonal.Cuts n}
    {cGL : FullMap.{u', uP, uA} E}
    {q : Quadratic (localWeilGroup F)}
    {L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)}
    {ψ : (unitaryIndex q (SplitBC.size b (n - c.last))).Param}
    {e : ((L.table (unitaryIndex q (SplitBC.size b (n - c.last))).extension).group
      ((unitaryIndex q (SplitBC.size b (n - c.last))).key ψ)).X ≃ₜ*
        points F E b (n - c.last)}
    {X : Weight (SplitBC.size b n) → Σ d : ℕ, LRep .nonarchimedean (weilSubgroup F E') d}
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (standardParabolic F E b c).M V}
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    {τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) E.Carrier) (W k)}
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ (points F E b (n - c.last)) U}
    (h : IsTemperedLeviParameter F E E' κ b c cGL q L ψ e X π τ σ) (s : QuadraticWeilLift F E') :
    TemperedOppositeBlocks (Unitary.level b c) X (fun _ Z => dualL (s.conjugateL Z)) := by
  obtain ⟨_,hq,_,hgl,⟨φ₀,h₀,φ,hφ,he⟩,_⟩ := h
  intro χ hχ
  rcases UnitaryBlocks.standard_cases χ hχ with rfl | ⟨k,j,hj⟩
  · apply zero
    rw [h₀]
    apply of_occurrence hφ
    intro w
    have hw : w.val ∈ q.val.ker := hq.symm ▸ w.property
    exact ⟨⟨w.val,hw⟩, he ⟨w.val,hw⟩ w.property 1⟩
  obtain ⟨A,B,ha,hb,ht,hd,_⟩ := hgl k (SplitBC.blockPos b c k j) (Nat.le_add_right _ _)
    (SplitBC.LeviBlocks.blockPos_lt_end c k j)
  rw [map_neg] at hb
  have hh := unitary s ha hb ht (hd s)
  rcases hj with rfl | rfl
  · exact hh.1
  · exact hh.2

end QuasiSplitUnitary
end Langlands.Endoscopy
