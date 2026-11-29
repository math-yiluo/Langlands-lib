import Mathlib.CategoryTheory.Galois.Full
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Connected quotients of a cyclic cover in a Galois category

Let `K` be a connected object of a Galois category with fibre functor `F`, and let a cyclic group
`M` act on `K` by endomorphisms `v m` that act transitively on the fibre `F.obj K`: any point of
the fibre is carried to any other by some `F.map (v m)` (the action need not be free). For a
morphism `f : K ⟶ E`, the elements `m` with `F.map f (F.map (v m) x) = F.map f x` form a subgroup
of `M` that does not depend on the point `x` (`cyclicCoverKernel`). When `E` is connected its
index is the size of the fibre of `E` (`index_cyclicCoverKernel`). Two subgroups of a cyclic group
with the same index coincide, so two connected quotients of `K` with fibres of the same size are
isomorphic (`nonempty_iso_of_card_fiber_eq`).
-/

universe u₁ u₂ w

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace Langlands.CategoryTheory.Galois

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] {F : C ⥤ FintypeCat.{w}}
  [FiberFunctor F]

section Cyclic

variable {M : Type*} [AddGroup M] {K : C} {v : M → (K ⟶ K)}

omit [GaloisCategory C] [FiberFunctor F] in
lemma map_add_apply (hvadd : ∀ a b, v (a + b) = v a ≫ v b) (a b : M) (x : F.obj K) :
    F.map (v (a + b)) x = F.map (v b) (F.map (v a) x) := by
  rw [hvadd, F.map_comp, FintypeCat.comp_apply]

omit [GaloisCategory C] [FiberFunctor F] in
lemma map_zero_apply (hv0 : v 0 = 𝟙 K) (x : F.obj K) : F.map (v 0) x = x := by
  rw [hv0, F.map_id, FintypeCat.id_apply]

omit [AddGroup M] in
/-- Whether `v m` fixes the image in `E` of a point of `K` does not depend on the point, as the
automorphisms of `F` act transitively on the fibre of the connected object `K` and commute with
`F.map (v m)` and `F.map f`. -/
lemma map_map_eq_iff_of_isConnected [IsConnected K] {E : C} (f : K ⟶ E) (m : M)
    (x y : F.obj K) :
    F.map f (F.map (v m) y) = F.map f y ↔ F.map f (F.map (v m) x) = F.map f x := by
  obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (Aut F) x y
  simp only [← mulAction_naturality, smul_left_cancel_iff]

variable (F v) in
/-- The subgroup of the elements `m` of `M` such that `v m` fixes the image in `E` of the point
`x` of `K` (equivalently, of every point of `K`, by `map_map_eq_iff_of_isConnected`). -/
def cyclicCoverKernel [IsConnected K] (hv0 : v 0 = 𝟙 K) (hvadd : ∀ a b, v (a + b) = v a ≫ v b)
    {E : C} (f : K ⟶ E) (x : F.obj K) : AddSubgroup M where
  carrier := {m | F.map f (F.map (v m) x) = F.map f x}
  zero_mem' := by
    change F.map f (F.map (v 0) x) = F.map f x
    rw [map_zero_apply hv0]
  add_mem' {a b} ha hb := by
    change F.map f (F.map (v (a + b)) x) = F.map f x
    rw [map_add_apply hvadd, (map_map_eq_iff_of_isConnected f b x _).2 hb]
    exact ha
  neg_mem' {a} ha := by
    change F.map f (F.map (v (-a)) x) = F.map f x
    have h := (map_map_eq_iff_of_isConnected f a x (F.map (v (-a)) x)).2 ha
    rw [← map_add_apply hvadd, neg_add_cancel, map_zero_apply hv0] at h
    exact h.symm

variable [IsConnected K] (hv0 : v 0 = 𝟙 K) (hvadd : ∀ a b, v (a + b) = v a ≫ v b)

include hv0 in
lemma mem_cyclicCoverKernel_iff {E : C} (f : K ⟶ E) (x : F.obj K) (m : M) :
    m ∈ cyclicCoverKernel F v hv0 hvadd f x ↔ F.map f (F.map (v m) x) = F.map f x :=
  Iff.rfl

/-- Two translates of `x` have the same image in `E` if and only if they differ by an element of
`cyclicCoverKernel`. -/
lemma map_map_eq_map_map_iff {E : C} (f : K ⟶ E) (x : F.obj K) (a b : M) :
    F.map f (F.map (v a) x) = F.map f (F.map (v b) x) ↔
      -a + b ∈ cyclicCoverKernel F v hv0 hvadd f x := by
  rw [mem_cyclicCoverKernel_iff, ← map_map_eq_iff_of_isConnected f (-a + b) x (F.map (v a) x),
    ← map_add_apply hvadd, add_neg_cancel_left, eq_comm]

/-- The subgroups attached to two morphisms out of `K` at the same point compare their fibres:
equal subgroups give equal identifications of points. -/
lemma map_eq_map_of_cyclicCoverKernel_eq
    (hv : ∀ x y : F.obj K, ∃ m, F.map (v m) x = y) {E E' : C} (f : K ⟶ E) (g : K ⟶ E')
    (x : F.obj K)
    (h : cyclicCoverKernel F v hv0 hvadd f x = cyclicCoverKernel F v hv0 hvadd g x)
    (z z' : F.obj K) (hz : F.map f z = F.map f z') : F.map g z = F.map g z' := by
  obtain ⟨a, rfl⟩ := hv x z
  obtain ⟨b, rfl⟩ := hv x z'
  rw [map_map_eq_map_map_iff hv0 hvadd] at hz ⊢
  rwa [← h]

/-- For a connected object `E`, the index of `cyclicCoverKernel` is the size of the fibre of `E`:
`m ↦ F.map f (F.map (v m) x)` identifies the quotient with the fibre. -/
lemma index_cyclicCoverKernel (hv : ∀ x y : F.obj K, ∃ m, F.map (v m) x = y) {E : C}
    [IsConnected E] (f : K ⟶ E) (x : F.obj K) :
    (cyclicCoverKernel F v hv0 hvadd f x).index = Nat.card (F.obj E) := by
  have : Nonempty (F.obj K) := ⟨x⟩
  let φ : M ⧸ cyclicCoverKernel F v hv0 hvadd f x → F.obj E :=
    Quotient.lift (fun m ↦ F.map f (F.map (v m) x)) (fun a b hab ↦
      (map_map_eq_map_map_iff hv0 hvadd f x a b).2 (QuotientAddGroup.leftRel_apply.mp hab))
  rw [AddSubgroup.index]
  refine Nat.card_congr (Equiv.ofBijective φ ⟨fun q₁ q₂ h ↦ ?_, fun y ↦ ?_⟩)
  · induction q₁ using QuotientAddGroup.induction_on with | H a => ?_
    induction q₂ using QuotientAddGroup.induction_on with | H b => ?_
    exact QuotientAddGroup.eq.mpr ((map_map_eq_map_map_iff hv0 hvadd f x a b).1 h)
  · obtain ⟨z, rfl⟩ := surjective_of_nonempty_fiber_of_isConnected F f y
    obtain ⟨m, rfl⟩ := hv x z
    exact ⟨(m : M ⧸ cyclicCoverKernel F v hv0 hvadd f x), rfl⟩

include hv0 hvadd in
/-- **Connected quotients of a cyclic cover.** If a cyclic group `M` acts on a connected object
`K` by endomorphisms `v m` acting transitively on `F.obj K`, two connected objects `E`,
`E'` receiving morphisms from `K` and having fibres of the same size are isomorphic. -/
theorem nonempty_iso_of_card_fiber_eq [IsAddCyclic M]
    (hv : ∀ x y : F.obj K, ∃ m, F.map (v m) x = y) {E E' : C} [IsConnected E] [IsConnected E']
    (f : K ⟶ E) (g : K ⟶ E') (hcard : Nat.card (F.obj E) = Nat.card (F.obj E')) :
    Nonempty (E ≅ E') := by
  obtain ⟨x⟩ := nonempty_fiber_of_isConnected F K
  have h : cyclicCoverKernel F v hv0 hvadd f x = cyclicCoverKernel F v hv0 hvadd g x := by
    rw [IsAddCyclic.addSubgroup_eq_iff_index_eq, index_cyclicCoverKernel hv0 hvadd hv,
      index_cyclicCoverKernel hv0 hvadd hv, hcard]
  have hfg := map_eq_map_of_cyclicCoverKernel_eq hv0 hvadd hv f g x h
  have hgf := map_eq_map_of_cyclicCoverKernel_eq hv0 hvadd hv g f x h.symm
  have hfs : Function.Surjective (F.map f) := surjective_of_nonempty_fiber_of_isConnected F f
  have hgs : Function.Surjective (F.map g) := surjective_of_nonempty_fiber_of_isConnected F g
  let Φ : F.obj E → F.obj E' := fun y ↦ F.map g (Function.surjInv hfs y)
  have hΦ (z : F.obj K) : Φ (F.map f z) = F.map g z :=
    hfg _ _ (Function.surjInv_eq hfs _)
  have hbij : Function.Bijective Φ := by
    refine ⟨fun y₁ y₂ h₁₂ ↦ ?_, fun y' ↦ ?_⟩
    · obtain ⟨z₁, rfl⟩ := hfs y₁
      obtain ⟨z₂, rfl⟩ := hfs y₂
      rw [hΦ, hΦ] at h₁₂
      exact hgf _ _ h₁₂
    · obtain ⟨z, rfl⟩ := hgs y'
      exact ⟨_, hΦ z⟩
  let e : F.obj E ≅ F.obj E' := FintypeCat.equivEquivIso (Equiv.ofBijective Φ hbij)
  let e' : (functorToAction F).obj E ≅ (functorToAction F).obj E' :=
    Action.mkIso e (fun σ ↦ by
      ext y
      obtain ⟨z, rfl⟩ := hfs y
      change Φ (σ • F.map f z) = σ • Φ (F.map f z)
      rw [mulAction_naturality, hΦ, hΦ, mulAction_naturality])
  exact ⟨(functorToAction F).preimageIso e'⟩

end Cyclic

end Langlands.CategoryTheory.Galois
