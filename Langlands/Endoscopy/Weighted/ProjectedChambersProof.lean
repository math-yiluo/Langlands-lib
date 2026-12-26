import Langlands.Endoscopy.Weighted.ProjectedChambers
import Langlands.Endoscopy.Weighted.RaoChambersProof
import Langlands.Endoscopy.Weighted.FaceExpansionProof

/-! # Proof of the projection of centralizer heights to a finer arrangement

The heights on `b` are the projections of the centralizer heights at chosen
lifts of the chambers. Chamber paths on `a` control the projected jumps, and
the common face values on the centralizer side give the face formula. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ChamberWeight
open Classical GMFamily Unramified
open scoped RealInnerProductSpace
universe e

namespace ProjectedChambers

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R' R : Finset E} {b a : Submodule ℝ E}

/-- A root of `R` with nonzero restriction to `b` restricts to a positive
multiple of the restriction of a root of `R'`, and the two roots have the
same sign at every point of `b`. -/
theorem exists_aligned_root (hR' : IsRootSet R')
    (align : ∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β)
    {α : E} (hα : α ∈ R) (hne : restrictedRoot b α ≠ 0) :
    ∃ β ∈ R', (∃ r : ℝ, 0 < r ∧ restrictedRoot b α = r • restrictedRoot b β) ∧
      ∀ x ∈ b, α ∈ posSet R x ↔ β ∈ posSet R' x := by
  obtain ⟨β,hβ,r,he⟩ := align α hα hne
  have hh : ∃ γ ∈ R', ∃ t : ℝ, 0 < t ∧ restrictedRoot b α = t • restrictedRoot b γ := by
    rcases lt_trichotomy 0 r with hr|hr|hr
    · exact ⟨β,hβ,r,hr,he⟩
    · exact (hne (by rw [he,← hr,zero_smul])).elim
    · refine ⟨-β,hR'.neg_mem hβ,-r,neg_pos.mpr hr,?_⟩
      rw [he]; simp [restrictedRoot]
  obtain ⟨γ,hγ,t,ht,he'⟩ := hh
  refine ⟨γ,hγ,⟨t,ht,he'⟩,?_⟩
  intro x hx
  have h : ⟪α,x⟫ = t * ⟪γ,x⟫ := by
    rw [← inner_restrictedRoot hx,he',Submodule.coe_smul,real_inner_smul_left,inner_restrictedRoot hx]
  simp only [posSet,Finset.mem_filter,hα,hγ,true_and,h,mul_pos_iff_of_pos_left ht]

/-- A root leaving a chamber across the wall `v` restricts to a nonnegative
multiple of `v`. -/
theorem exists_nonneg_smul_wall_of_mem_sdiff {P Q : Finset E} {v : b}
    (hP : P ∈ parabolics R' b) (hadj : IsAdjacentAlong R' b P Q v)
    {β : E} (hβ : β ∈ P \ Q) :
    ∃ t : ℝ, 0 ≤ t ∧ restrictedRoot b β = t • v := by
  obtain ⟨hβP,hβQ⟩ := Finset.mem_sdiff.mp hβ
  obtain ⟨x,hx,ex⟩ := (Finset.mem_filter.mp hP).2
  have hβR := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1 hβP
  have ht : ∃ t : ℝ, restrictedRoot b β = t • v := by
    by_contra! hn
    exact hβQ ((hadj.2.2 β hβR hn).1 hβP)
  obtain ⟨t,ht⟩ := ht
  refine ⟨t,?_,ht⟩
  have hv := simpleRoot_pos (R := R') (h := ⟨x,hx.1⟩) (v := v) (ex ▸ hadj.1)
  rw [Submodule.coe_inner] at hv
  rw [ex] at hβP
  have hp := (Finset.mem_filter.mp hβP).2
  rw [← inner_restrictedRoot hx.1,ht,Submodule.coe_smul,real_inner_smul_left] at hp
  exact (pos_of_mul_pos_left hp hv.le).le

/-- Let `S` lie above the regular point `x` of `b` and `S'` above `y`. If every
root of `R'` positive at `x` and negative at `y` restricts to a nonnegative
multiple of `v`, then so does every root of `S` outside `S'`. -/
theorem exists_nonneg_smul_of_mem_sdiff (hR' : IsRootSet R') (hR : IsRootSet R)
    (align : ∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β)
    {x y : E} (hx : IsRegular R' b x) (hy : IsRegular R' b y)
    {S S' : Finset E} (hS : S ∈ parabolics R a) (hxS : posSet R x ⊆ S) (hyS : posSet R y ⊆ S')
    (v : b) (chg : ∀ β ∈ posSet R' x \ posSet R' y, ∃ r : ℝ, 0 ≤ r ∧ restrictedRoot b β = r • v)
    {α : E} (hα : α ∈ S \ S') :
    ∃ t : ℝ, 0 ≤ t ∧ restrictedRoot b α = t • v := by
  by_cases hne : restrictedRoot b α = 0
  · exact ⟨0,le_rfl,by rw [hne,zero_smul]⟩
  obtain ⟨hαS,hαS'⟩ := Finset.mem_sdiff.mp hα
  have hαR := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hαS
  obtain ⟨β,hβ,⟨r,hr,he⟩,hs⟩ := exists_aligned_root hR' align hαR hne
  have hβx : β ∈ posSet R' x := by
    apply (hs x hx.1).1
    refine Finset.mem_filter.mpr ⟨hαR,?_⟩
    have hz : ⟪α,x⟫ ≠ 0 := by
      have hn : restrictedRoot b β ≠ 0 := fun h => hne (by rw [he,h,smul_zero])
      rw [← inner_restrictedRoot hx.1, he, Submodule.coe_smul,real_inner_smul_left,
        inner_restrictedRoot hx.1]
      exact mul_ne_zero hr.ne' (hx.2 _ hβ hn)
    by_contra! hn
    have hm := hxS (Finset.mem_filter.mpr ⟨hR.neg_mem hαR, by
      rw [inner_neg_left]; exact neg_pos.mpr (lt_of_le_of_ne hn hz)⟩)
    obtain ⟨z,_,ez⟩ := (Finset.mem_filter.mp hS).2
    rw [ez] at hαS hm
    have h₁ := (Finset.mem_filter.mp hαS).2
    have h₂ := (Finset.mem_filter.mp hm).2
    rw [inner_neg_left] at h₂
    exact (not_lt.mpr (neg_nonpos.mpr h₁.le)) h₂
  obtain ⟨t,ht,het⟩ := chg β (Finset.mem_sdiff.mpr ⟨hβx,fun h => hαS' (hyS ((hs y hy.1).2 h))⟩)
  exact ⟨r*t,mul_nonneg hr.le ht,by rw [he,het,mul_smul]⟩

/-- Under the hypotheses of `exists_nonneg_smul_of_mem_sdiff`, the difference
of the projections of `-H` at the two centralizer chambers is a nonnegative
multiple of `v`. The proof sums the projected jumps along a chamber path. -/
theorem exists_nonneg_smul_heights_sub (hR' : IsRootSet R')
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hle : b ≤ a)
    (align : ∀ α ∈ R, restrictedRoot b α ≠ 0 →
      ∃ β ∈ R', ∃ r : ℝ, restrictedRoot b α = r • restrictedRoot b β)
    {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H))
    {x y : E} (hx : IsRegular R' b x) (hy : IsRegular R' b y)
    {S S' : Finset E} (hS : S ∈ parabolics R a) (hS' : S' ∈ parabolics R a)
    (hxS : posSet R x ⊆ S) (hyS : posSet R y ⊆ S') (v : b)
    (chg : ∀ β ∈ posSet R' x \ posSet R' y, ∃ r : ℝ, 0 ≤ r ∧ restrictedRoot b β = r • v) :
    ∃ t : ℝ, 0 ≤ t ∧ -restrictedRoot b (H S) - -restrictedRoot b (H S') = t • v := by
  obtain ⟨L⟩ := raoChambers.{e}.1 E R a hR ha S hS S' hS'
  let f (i : Fin (L.length + 1)) := -restrictedRoot b (H (L.chamber i))
  have hstep (i : Fin L.length) : ∃ t : ℝ, 0 ≤ t ∧ f i.castSucc - f i.succ = t • v := by
    obtain ⟨α,hα,hw⟩ := exists_root_of_mem_simpleRoots ⟨L.wall i,(L.adjacent i).1⟩
    have hw' : restrictedRoot a α = L.wall i := hw
    have hout : α ∉ L.chamber i.succ := by
      obtain ⟨z,hz,ez⟩ := (Finset.mem_filter.mp (L.valid i.succ)).2
      have hv := simpleRoot_pos (R := R) (h := ⟨z,hz.1⟩) (v := -L.wall i)
        (ez ▸ (L.adjacent i).2.1)
      rw [Submodule.coe_inner,Submodule.coe_neg,inner_neg_left,← hw',
        inner_restrictedRoot hz.1] at hv
      rw [ez]
      exact fun h => (not_lt.mpr (neg_nonpos.mpr (Finset.mem_filter.mp h).2.le)) hv
    obtain ⟨r,hr,he⟩ := exists_nonneg_smul_of_mem_sdiff hR' hR align hx hy hS hxS hyS v chg
      (L.leaving i (Finset.mem_sdiff.mpr ⟨hα,hout⟩))
    obtain ⟨c,hc,hc'⟩ := hH _ (L.valid i.castSucc) _ (L.valid i.succ) _ (L.adjacent i)
    have hj := congrArg (fun w : a => b.orthogonalProjectionOnto (w : E)) hc'
    simp only [Pi.neg_apply,Submodule.coe_sub,Submodule.coe_neg,Submodule.coe_smul,
      map_sub,map_neg,map_smul,← hw'] at hj
    rw [show (restrictedRoot a α : E) = a.starProjection α from rfl,
      Submodule.orthogonalProjectionOnto_starProjection_of_le hle] at hj
    refine ⟨c*r,mul_nonneg hc hr,?_⟩
    rw [mul_smul,← he]
    exact hj
  choose t ht eq using hstep
  refine ⟨∑ i, t i,Finset.sum_nonneg fun i _ => ht i,?_⟩
  rw [Finset.sum_smul,← Finset.sum_congr rfl (fun i _ => eq i),Finset.sum_sub_distrib]
  have he := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  simpa only [f,L.start,L.finish] using sub_eq_sub_iff_add_eq_add.mpr he.symm

theorem starProjection_starProjection {V W : Submodule ℝ E} (hle : V ≤ W) (x : E) :
    V.starProjection (W.starProjection x) = V.starProjection x :=
  congrArg (fun f : E →L[ℝ] E => f x) (Submodule.starProjection_comp_starProjection_of_le hle)

end ProjectedChambers

open ProjectedChambers in
/-- Projection of a centralizer height system to a finer arrangement on a
smaller Levi space, with the face formula. -/
theorem projectedChambers : ProjectedChambersStatement.{e} := by
  intro E _ _ _ R' R b a hR' hb hR ha hle align H hH
  have hl (P : parabolics R' b) : ∃ (x : E) (S : Finset E),
      IsRegular R' b x ∧ P.val = posSet R' x ∧ S ∈ parabolics R a ∧ posSet R x ⊆ S := by
    obtain ⟨x,hx,hp⟩ := (Finset.mem_filter.mp P.property).2
    obtain ⟨S,hS,hs⟩ := exists_parabolic_posSet_subset hR (hle hx.1)
    exact ⟨x,S,hx,hp,hS,hs⟩
  choose x S hx hp hS hs using hl
  let T := fun P => if h : P ∈ parabolics R' b then
      restrictedRoot b (H (S ⟨P,h⟩)) else 0
  have hT : IsPositiveOrthogonalSet R' b (-T) := by
    intro P hP Q hQ v hv
    simp only [T,Pi.neg_apply,dite_eq_left hP,dite_eq_left hQ]
    refine exists_nonneg_smul_heights_sub hR' hR ha hle align hH (hx ⟨P,hP⟩) (hx ⟨Q,hQ⟩)
      (hS _) (hS _) (hs _) (hs _) v ?_
    rw [← hp,← hp]
    exact fun _ h => exists_nonneg_smul_wall_of_mem_sdiff hP hv h
  have under : HeightsUnder R' R b a T H := by
    intro y hy U hU hu
    let P : parabolics R' b := ⟨_,posSet_mem_parabolics hy⟩
    obtain ⟨t,_,ht⟩ := exists_nonneg_smul_heights_sub hR' hR ha hle align hH (hx P) hy
      (hS P) hU (hs P) hu 0 (by rw [← hp]; simp [P])
    rw [smul_zero,sub_eq_zero,neg_inj] at ht
    rw [show T (posSet R' y) = restrictedRoot b (H (S P)) from dite_eq_left P.property,ht]
    rfl
  refine ⟨T,hT,under,?_⟩
  intro D Q hQ P hP hsub U hU hu
  obtain ⟨y,hy,ey⟩ := (Finset.mem_filter.mp hP).2
  obtain ⟨hz,ez⟩ := D.represents Q hQ
  have hzu : posSet R (D.x Q) ⊆ posSet R y := by
    intro α hα
    obtain ⟨hαR,hpos⟩ := Finset.mem_filter.mp hα
    have hn : restrictedRoot b α ≠ 0 := by
      intro he
      rw [← inner_restrictedRoot hz,he,Submodule.coe_zero,inner_zero_left] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨β,_,_,sign⟩ := exists_aligned_root hR' align hαR hn
    apply (sign y hy.1).2
    rw [← ey]
    apply hsub
    rw [← ez]
    exact (sign _ hz).1 hα
  obtain ⟨V,hV,hv⟩ := exists_parabolic_posSet_subset hR (hle hy.1)
  have hzero : IsPositiveOrthogonalSet R a (-(0 : Finset E → a)) := by
    intro _ _ _ _ _ _
    exact ⟨0,le_rfl,by simp⟩
  obtain ⟨k,hk⟩ := faceExpansion.{e}.1 E R a hR ha H ⟨H,0,hH,hzero,(sub_zero H).symm⟩
  have hq : posSet R (D.x Q) ∈ faces R a :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),D.x Q,hle hz,rfl⟩
  have he := (hk _ hq V hV (hzu.trans hv)).symm.trans (hk _ hq U hU hu)
  have hle' : faceSpace R' b Q ≤ faceSpace R a (posSet R (D.x Q)) := by
    rw [faceSpace_eq_centralSpace hR' hb hQ,faceSpace_eq_centralSpace hR ha hq]
    exact D.centers Q hQ
  rw [ey,under y hy V hV hv,starProjection_starProjection (show faceSpace R' b Q ≤ b from inf_le_left),
    ← starProjection_starProjection hle' (H V),he,starProjection_starProjection hle']

end Langlands.Endoscopy.Weighted.ChamberWeight
