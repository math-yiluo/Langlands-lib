import Langlands.Stabilization.Geometric.UnipotentRegularPaths
import Langlands.Stabilization.Geometric.RegularProjectionFibre

/-! # Regular orbital patterns on a designated component -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {ζ : W.Character} {V : Finset (Place F)}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {δ : ζ.RegularStableClass V} {w : V}
    {p q : (G.localGroup w.val).toMultipleGroup.points}

def OnComponent (a : ↥(factors δ w)) (j : (G.localGroup w.val).Index) : Prop :=
  ∃ x ∈ a.val, x.1 = j

include hV in
theorem onComponent_iff {a : ↥(factors δ w)} (hp : p ∈ a.val)
    (j : (G.localGroup w.val).Index) : OnComponent a j ↔ p.1 = j := by
  refine ⟨?_,fun h => ⟨p,hp,h⟩⟩
  rintro ⟨x,hx,he⟩
  rw [factor_eq_orbit hV (a := a) hp] at hx
  obtain ⟨z,g,rfl⟩ := hx
  exact he

abbrev ComponentFactors (δ : ζ.RegularStableClass V) (w : V) (j : (G.localGroup w.val).Index) :=
  {a : ↥(factors δ w) // OnComponent a j}

/-- Representatives of the rational classes in just the component of `p`. -/
structure SameComponent (W : GlobalCentralTorus G) (w : V)
    (p : (G.localGroup w.val).toMultipleGroup.points) {J : Type}
    (x : J → (G.localGroup w.val).toMultipleGroup.points) : Prop where
  component : ∀ a, (x a).1 = p.1
  regular : ∀ a, RegularAt W w (x a)
  geometric : ∀ a, GeometricAt (M := G) w p (x a)
  covers : ∀ y : (G.localGroup w.val).toMultipleGroup.points, y.1 = p.1 →
    RegularAt W w y → GeometricAt (M := G) w p y →
    ∃ a, RationalAt (M := G) w (x a) y
  unique : ∀ a b, RationalAt (M := G) w (x a) (x b) → a = b

include hV in
theorem SameComponent.index {J : Type} {x : J → (G.localGroup w.val).toMultipleGroup.points}
    (hx : SameComponent W w p x) (hp : Occurs δ w p) :
    ∃ e : J ≃ ComponentFactors δ w p.1, ∀ a, x a ∈ (e a).val.val := by
  choose i hi using fun a => occurs_iff_mem.mp (hp.of_geometric hV (hx.regular a) (hx.geometric a))
  let j : J → ComponentFactors δ w p.1 := fun a => ⟨i a,x a,hi a,hx.component a⟩
  have inj : Function.Injective j := by
    intro a b he
    exact hx.unique a b ((same_factor_iff hV (hi a) (hi b)
      ((hx.geometric a).across (hx.geometric b))).mp (congrArg Subtype.val he))
  have surj : Function.Surjective j := by
    intro b
    obtain ⟨y,hy,hg⟩ := exists_geometric hV hp b.val
    have ho : Occurs δ w y := occurs_iff_mem.mpr ⟨b.val,hy⟩
    have hj := (onComponent_iff hV (a := b.val) hy p.1).mp b.property
    obtain ⟨a,ha⟩ := hx.covers y hj ho.regular hg
    exact ⟨a,Subtype.ext ((same_factor_iff hV (hi a) hy ((hx.geometric a).across hg)).mpr ha)⟩
  exact ⟨Equiv.ofBijective j ⟨inj,surj⟩,hi⟩

def archPlace (w : InfinitePlace F) : {i : V // ¬ i.val.isRight} :=
  ⟨⟨.inl w,hV w⟩,by simp⟩

def InComponent (x : G.Points V) (y : InfinitePatterns δ) : Prop :=
  ∀ w : InfinitePlace F, OnComponent (y.val (archPlace hV w)) (x.1 (archPlace hV w).val)

variable {x : G.Points V} {c : ↥δ.orbits}

abbrev Selected (δ : ζ.RegularStableClass V) (x : G.Points V) :=
  {y : InfinitePatterns δ // InComponent hV x y}

def extract (x : G.Points V) (y : Selected hV δ x) :
    ∀ w, ComponentFactors δ (archPlace hV w).val (x.1 (archPlace hV w).val) :=
  fun w => ⟨y.val.val (archPlace hV w),y.property w⟩

theorem extract_injective (x : G.Points V) : Function.Injective (extract (δ := δ) hV x) := by
  intro y z he
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rcases i with ⟨⟨w|w,hw⟩,h⟩
  · exact congrArg Subtype.val (congrFun he w)
  · simp at h

/-- Assemble any choices in the specified infinite components. Keep the
finite factors of a single global representative to witness compatibility. -/
theorem extract_surjective (hx : x ∈ c.val.val) :
    Function.Surjective (extract (δ := δ) hV x) := by
  intro y
  let t : Box δ := fun i => match i with
    | ⟨.inl w,_⟩ => (y w).val
    | ⟨.inr w,hw⟩ => project δ c ⟨.inr w,hw⟩
  obtain ⟨u,hu⟩ := choose_point δ t
  have hj : u.1 = x.1 := by
    funext i
    rcases i with ⟨w|w,hw⟩
    · exact (onComponent_iff hV (a := (y w).val) (hu ⟨.inl w,hw⟩) _).mp (y w).property
    · exact (G.finite_index_subsingleton w).elim _ _
  have ht := (compatible_iff hV δ t).mp ⟨c,u,x,hu,hx,hj⟩
  let b : InfinitePatterns δ := ⟨(splitPlaces δ t).2,⟨⟨t,ht⟩,rfl⟩⟩
  exact ⟨⟨b,fun w => (y w).property⟩,rfl⟩

def componentEquiv (hx : x ∈ c.val.val) :
    Selected hV δ x ≃ ∀ w, ComponentFactors δ (archPlace hV w).val (x.1 (archPlace hV w).val) :=
  Equiv.ofBijective (extract hV x) ⟨extract_injective hV x,extract_surjective hV hx⟩

variable {Y : InfinitePlace F → Type} (s : ∀ w, Finset (Y w))

/-- Reindex the selected patterns by a product of transversals. -/
def transversalEquiv (hx : x ∈ c.val.val)
    (e : ∀ w, ComponentFactors δ (archPlace hV w).val (x.1 (archPlace hV w).val) ≃ ↥(s w)) :
    Selected hV δ x ≃ ↥(Fintype.piFinset s) :=
  ((componentEquiv hV hx).trans (Equiv.piCongrRight e)).trans
    { toFun := fun a => ⟨fun w => (a w).val,Fintype.mem_piFinset.mpr fun w => (a w).property⟩
      invFun := fun b w => ⟨b.val w,Fintype.mem_piFinset.mp b.property w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Langlands.Stabilization.Geometric.RegularOrbit
