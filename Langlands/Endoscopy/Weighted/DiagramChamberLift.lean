import Langlands.Endoscopy.Weighted.DiagramChamberProjection
import Langlands.LinearAlgebra.RootDatumIsogenyChambers

/-! # Realization of the integral chamber in the absolute Weyl groups -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard DiagramRootSymmetry
open scoped Classical

namespace AbsoluteWord

/-- Carry a regular functional into a specified positive system by
maximizing the set of its positive roots carried to positive roots. -/
theorem orient (D : BasedDatum.{0,0,0}) (b : D.datum.Base) (f : D.X →ₗ[ℤ] ℤ)
    (hf : ∀ j, f (D.datum.root j) ≠ 0) :
    ∃ w : D.datum.weylGroup, ∀ j, b.IsPos (w.val.indexEquiv j) ↔ 0 < f (D.datum.root j) := by
  let := D.datum.indexNeg
  let good (w : D.datum.weylGroup) := {j | 0 < f (D.datum.root j) ∧ b.IsPos (w.val.indexEquiv j)}
  obtain ⟨_,⟨w,rfl⟩,hmax⟩ := (Set.range good).toFinite.exists_maximal (Set.range_nonempty good)
  let l := f.comp w.val.weightEquiv.symm.toLinearMap
  have hl (j) : l (D.datum.root (w.val.indexEquiv j)) = f (D.datum.root j) := by
    change f (w.val.weightEquiv.symm _) = _
    rw [← show w.val.weightEquiv (D.datum.root j) = D.datum.root (w.val.indexEquiv j) from
      w.val.toHom.root_weightMap_apply _ _ j,LinearEquiv.symm_apply_apply]
  have hr (j) : l (D.datum.root j) ≠ 0 := by
    obtain ⟨i,rfl⟩ := w.val.indexEquiv.surjective j
    rw [hl]
    exact hf i
  have hs (j) (hj : j ∈ b.support) : 0 < l (D.datum.root j) := by
    by_contra! hn
    let v := RootPairing.weylGroup.ofIdx D.datum j * w
    have hsub : good w ⊆ good v := by
      rintro i ⟨hi,hp⟩
      have he : w.val.indexEquiv i ≠ j := by
        rintro rfl
        rw [hl] at hn
        exact hn.not_gt hi
      exact ⟨hi,hp.reflectionPerm hj he⟩
    have hrev : good v ⊆ good w := hmax (Set.mem_range_self v) hsub
    let k := w.val.indexEquiv.symm (-j)
    have hk : w.val.indexEquiv k = -j := w.val.indexEquiv.apply_symm_apply _
    have hnew : k ∈ good v := by
      constructor
      · rw [← hl,hk,show D.datum.root (-j) = -D.datum.root j by simp,map_neg]
        exact neg_pos.mpr (lt_of_le_of_ne hn (hr j))
      · change b.IsPos (D.datum.reflectionPerm j (w.val.indexEquiv k))
        rw [hk]
        change b.IsPos (D.datum.reflectionPerm j (D.datum.reflectionPerm j j))
        rw [D.datum.reflectionPerm_self]
        exact b.isPos_of_mem_support hj
    have h := (hrev hnew).2
    rw [hk,RootPairing.Base.IsPos.neg_iff_not] at h
    exact h (b.isPos_of_mem_support hj)
  refine ⟨w,fun j => ?_⟩
  rw [Langlands.LinearAlgebra.RootDatumIsogeny.isPos_iff_functional_pos b l hr hs,hl]

variable {Λ : Type} [Group Λ] {J : Type*} [Group J] [MulDistribMulAction Λ J] {n : Λ → J}

/-- The absolute action contains the Weyl permutations, and the chosen
positive system comes from a base of this root datum. -/
structure WeylAction (D : BasedDatum.{0,0,0}) (u : AbsoluteWord D.I n) where
  b : D.datum.Base
  pos : ∀ j, j ∈ u.o.pos ↔ b.IsPos j
  lift : ∀ w : D.datum.weylGroup, ∃ l, ∀ j, u.o.act l j = w.val.indexEquiv j

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} {a : DiagramRootSymmetry C Λ}
  {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

private theorem regular (r : Roots C) : r.val w.y ≠ 0 := by
  have hr := w.regular (a.orientation.select r)
  unfold RootOrientation.select at hr
  split at hr
  · exact hr
  · change (-r.val) w.y ≠ 0 at hr
    rwa [LinearMap.neg_apply,neg_ne_zero] at hr

namespace WeylAction
section
variable {Q₀ : BasedDatum.{0,0,0}}
variable {u : AbsoluteWord Q₀.I n} (d : WeylAction Q₀ u)

include d in
theorem chamber (p : a.orientation.Projection u.o u.pull) (f : Q₀.X →ₗ[ℤ] ℤ)
    (hf : ∀ j, ∃ m : ℤ, 0 < m ∧ f (Q₀.datum.root j) = m * (p.index j).val w.y) :
    ∃ l : ChamberLift w u, l.projection = p := by
  have hr (j) : f (Q₀.datum.root j) ≠ 0 := by
    obtain ⟨m,hm,he⟩ := hf j
    rw [he]
    exact mul_ne_zero hm.ne' (regular w _)
  obtain ⟨v,hv⟩ := orient Q₀ d.b f hr
  obtain ⟨l,hl⟩ := d.lift v
  refine ⟨⟨p,l,fun j => ?_⟩,rfl⟩
  obtain ⟨m,hm,he⟩ := hf j
  rw [hl,d.pos,hv,he,mul_pos_iff_of_pos_left hm]

end

variable {u : AbsoluteWord D.I n} (d : WeylAction D u)
variable (hb : T.θ.indexEquiv '' D.simple = D.simple)

include d in
theorem ambient (p : a.orientation.Projection u.o u.pull)
    (hp : ∀ j, p.index j = C.primitiveRestriction hb j) :
    ∃ l : ChamberLift w u, l.projection = p := by
  apply d.chamber w p (D.datum.flip.toLinearMap (C.g w.y))
  intro j
  change ∃ m : ℤ, 0 < m ∧ diagramRestriction C j w.y = m * (p.index j).val w.y
  rcases (C.primitive_eq hb).mp (hp j).symm with he|he
  · exact ⟨1,by decide,by rw [he,one_mul]⟩
  · exact ⟨2,by decide,he _⟩

theorem centralizer {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots C ε) {v : AbsoluteWord G.I n} (e : WeylAction G v)
    (p : a.orientation.Projection v.o v.pull) (hp : ∀ j, p.index j = C.centralizerIndex hb hc j) :
    ∃ l : ChamberLift w v, l.projection = p := by
  apply e.chamber w p (G.datum.flip.toLinearMap w.y)
  intro j
  change ∃ m : ℤ, 0 < m ∧ G.datum.root' j w.y = m * (p.index j).val w.y
  rcases (C.centralizerIndex_eq hb hc).mp (hp j).symm with he|he
  · exact ⟨1,by decide,by rw [he,one_mul]⟩
  · exact ⟨2,by decide,he _⟩

theorem endoscopic {Q : BasedDatum.{0,0,0}} {s : D.Y →+ Additive ℂˣ}
    (f : Q.X →ₗ[ℤ] D'.X) (hu : C.EndoscopicRoots s (fun j => f (Q.datum.root j)))
    {v : AbsoluteWord Q.I n} (e : WeylAction Q v) (p : a.orientation.Projection v.o v.pull)
    (hp : ∀ j, p.index j = C.endoscopicIndex hb hu j) :
    ∃ l : ChamberLift w v, l.projection = p := by
  apply e.chamber w p ((D'.datum.flip.toLinearMap (T.π (C.g w.y))).comp f)
  intro j
  obtain ⟨m,hm,he⟩ := (C.endoscopicIndex_eq hb hu).mp (hp j).symm
  exact ⟨m,hm,he w.y⟩

end WeylAction
end AbsoluteWord
end Langlands.Endoscopy.Weighted
