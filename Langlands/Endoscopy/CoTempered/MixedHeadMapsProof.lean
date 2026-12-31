import Langlands.Endoscopy.CoTempered.MixedHeadMaps

/-! # The component maps and their endoscopic splits -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Packet MixedDiagonalKeys
open scoped Classical
universe u v w i t
namespace MixedHead.Maps
variable {C : ECR.Catalog.{u,v,w}} {X Y Z : ECR.Parameter.{u,v,w,i} C}
    {W : Type t} (M : MixedBlocks W) (b : W × ℕ+ × ℕ+ → C.Block)

private theorem diagonalList : Finset.univ.val.map (diagonalBlock (C := C) M b) =
    {b (M.rho,⟨M.n+2,by omega⟩,1)} +
      if h : 0 < M.n then {b (M.rho,⟨M.n,h⟩,1)} else 0 := by
  have enum {α : Type} {β : Type w} [Fintype α] (f : α → β) :
      Finset.univ.val.map f = ∑ j, ({f j} : Multiset β) := by
    rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_map_singleton (Finset.univ.val.map f),
      Multiset.map_map]
    rfl
  rw [enum, Fintype.sum_option]
  split
  · rename_i h
    let _ : Unique (PLift (0 < M.n)) := ⟨⟨⟨h⟩⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    rfl
  · rename_i h
    let _ : IsEmpty (PLift (0 < M.n)) := ⟨fun i => h i.down⟩
    rw [Fintype.sum_empty]
    rfl

private theorem dimensions (d : ℕ)
    (hd : ∀ l m : ℕ+, C.dim (b (M.rho,l,m)) = d * l.val * m.val) :
    (C.dimension (Finset.univ.val.map (fun _ : Unit => mixedBlock (C := C) M b)) : ZMod 2) = 0 ∧
    (C.dimension (Finset.univ.val.map (diagonalBlock (C := C) M b)) : ZMod 2) = 0 := by
  have val : C.dimension (Finset.univ.val.map (diagonalBlock (C := C) M b)) = d * (M.n+1) * 2 := by
    rw [diagonalList, ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add]
    split
    · rename_i h
      rw [Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_singleton,
        Multiset.sum_singleton, hd ⟨M.n+2, by omega⟩ 1, hd ⟨M.n,h⟩ 1]
      simp only [PNat.mk_coe, PNat.one_coe]
      ring
    · rename_i h
      simp [hd, show M.n = 0 by omega]
  rw [val]
  have hm : C.dim (mixedBlock (C := C) M b) = d * (M.n+1) * 2 := hd ⟨M.n+1,by omega⟩ 2
  simp [ECR.Catalog.dimension, hm, show (2 : ZMod 2) = 0 by decide]

variable {M b} (D : Maps X Y Z M b)

private theorem zero (ha : Y.sArthur = e (D.P.added ())) :
    D.correct 0 = M.correctionElement D.generator := by
  have side0 : D.side 0 = 1 := by simp [side, ha, e]
  have high : D.generator M.rho ⟨M.n+2,by omega⟩ = e (D.Q.added none) := by
    simp [generator]
  have low (h : 0 < M.n) : D.generator M.rho ⟨M.n,h⟩ = e (D.Q.added (some ⟨h⟩)) := by
    simp [generator]
  rw [MixedBlocks.correctionElement, high]
  funext j
  obtain ⟨i,rfl⟩ := D.Q.idx.surjective j
  rcases i with i | (_|⟨h⟩)
  · split
    · rw [low]
      simp [correct, Places.added, e]
    · simp [correct, Places.added, e]
  · split
    · rw [low]
      simp [correct, Places.added, e, side0]
    · simp [correct, Places.added, e, side0]
  · rw [dite_eq_left h.down, low]
    simp [correct, Places.added, e, side0]

private theorem baseArthur (hb : ∀ z, C.arthurDim (b z) = z.2.2.val)
    (hx : X.blocks = (discrete M.base).map b) (j : X.I) : C.arthurDim (X.block j) = 1 := by
  have mem : X.block j ∈ X.blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (Multiset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))))
  rw [hx, discrete, Multiset.map_map] at mem
  obtain ⟨z,_,h⟩ := Multiset.mem_map.mp mem
  rw [← h, Function.comp_apply, hb]
  rfl

end MixedHead.Maps
open MixedHead

theorem mixedHeadMaps : MixedHeadMapsStatement.{u,v,w,i,t} := by
  intro places C X Y Z W M b d hb hd sign group good goodD hx hy hz
  let S := fun _ : Unit => mixedBlock (C := C) M b
  let T := diagonalBlock (C := C) M b
  have one : Finset.univ.val.map S = {mixedBlock (C := C) M b} := by simp [S]
  constructor
  · obtain ⟨P⟩ := (places X Y S).1 sign (fun _ => good) (by
      rw [one, hx, hy, MixedBlocks.residual, Multiset.map_add, Multiset.map_singleton]; rfl)
    obtain ⟨Q⟩ := (places X Z T).1 (fun a => by rw [group]; exact sign a) goodD (by
      rw [hx, hz, Maps.diagonalList, discrete, discrete, MixedBlocks.diagonal]
      simp only [Multiset.map_add, Multiset.map_singleton, add_assoc]
      split <;> simp only [Multiset.map_singleton, Multiset.map_zero])
    exact ⟨⟨P,Q⟩⟩
  intro D
  obtain ⟨old,drop,arthur,p⟩ := (places X Y S).2 D.P
  have q := ((places X Z T).2 D.Q).2.2.2
  obtain ⟨m0,d0⟩ := Maps.dimensions (C := C) M b d hd
  have ha : Y.sArthur = e (D.P.added ()) := by
    rw [arthur (Maps.baseArthur hb hx) (fun _ => by unfold S mixedBlock; rw [hb]; exact ⟨1,rfl⟩)]
    simp
  have restrict (s) : D.Q.erase (D.correct s) = D.P.erase s := by
    funext j
    change D.correct s (D.Q.idx (.inl j)) = _
    simp [Maps.correct]
  have common (s j) : D.correct s (D.Q.added j) = D.side s := by
    simp [Maps.correct, Places.added]
  have det (s) : X.family.det (D.P.erase s) = Y.family.det s := by
    rw [(p s (s (D.P.added ())) (fun j => by cases j; rfl)).1, m0, mul_zero, add_zero]
  refine ⟨old,drop (),ha,D.zero ha,det,?_,restrict,?_⟩
  · intro s
    rw [(q _ _ (common s)).1, restrict, d0, mul_zero, add_zero, det]
  intro s
  have h := (p (s + Y.sArthur) (D.side s) (fun j => by cases j; rfl)).2
  have er : D.P.erase (s + Y.sArthur) = D.P.erase s := by rw [map_add,ha,drop,add_zero]
  rw [er, one] at h
  have h' := (q _ _ (common s)).2
  rw [restrict] at h'
  exact ⟨h.1,h.2,h'⟩

end Langlands.Endoscopy.CoTempered
