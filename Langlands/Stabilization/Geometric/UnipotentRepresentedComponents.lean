import Langlands.Stabilization.Geometric.UnipotentMixedGenerators
import Langlands.Stabilization.Geometric.UnipotentDescentGenerators
import Langlands.Stabilization.Geometric.UnipotentComponentPatterns
import Langlands.Stabilization.Geometric.FrameHeights

/-! # Represented components of a regular stable class -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric
open GeometricTests RegularOrbit

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V) {δ : ζ.RegularStableClass V}

namespace RegularOrbit

/-- The local components on which at least one ordinary factor occurs. -/
abbrev RepresentedAt (δ : ζ.RegularStableClass V) (w : V) :=
  {j : (G.localGroup w.val).Index // Nonempty (ComponentFactors δ w j)}

variable {w : V} {p : (G.localGroup w.val).toMultipleGroup.points}

theorem Occurs.component (hp : Occurs δ w p) : Nonempty (ComponentFactors δ w p.1) := by
  obtain ⟨a,ha⟩ := occurs_iff_mem.mp hp
  exact ⟨a,p,ha,rfl⟩

include hV in
theorem represented_iff_geometric (hp : Occurs δ w p) (j : (G.localGroup w.val).Index) :
    Nonempty (ComponentFactors δ w j) ↔
    ∃ q : (G.localGroup w.val).toMultipleGroup.points,
      q.1 = j ∧ RegularAt W w q ∧ GeometricAt (M := G) w p q := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨q,hq,hg⟩ := exists_geometric hV hp a
    exact ⟨q,(onComponent_iff hV (a := a) hq j).mp ha,
      (occurs_iff_mem.mpr ⟨a,hq⟩).regular,hg⟩
  · rintro ⟨q,rfl,hq,hg⟩
    exact (Occurs.of_geometric hV hp hq hg).component

end RegularOrbit

namespace DistributionBasis.RegularLifts

variable (R : DistributionBasis.RegularLifts δ)

theorem pointOf_occurs (i : ↥R.represented) (w : V) :
    Occurs δ w (atPlace w (R.pointOf i)) :=
  ⟨_,(R.orbitOf i).property,_,R.pointOf_mem i,rfl⟩

def archIndices (i : ↥R.represented) (v : InfinitePlace F) :
    RepresentedAt δ (archPlace hV v).val :=
  ⟨i.val (archPlace hV v).val,by
    rw [← R.pointOf_index i]
    exact (R.pointOf_occurs i _).component⟩

theorem archIndices_injective : Function.Injective (R.archIndices hV) := by
  intro i j h
  apply Subtype.ext
  funext w
  rcases w with ⟨v|v,hv⟩
  · exact congrArg Subtype.val (congrFun h v)
  · exact (G.finite_index_subsingleton v).elim _ _

/-- Supply the finite coordinates from one orbit. The height condition
survives independent choices even when the infinite components vary. -/
theorem archIndices_surjective : Function.Surjective (R.archIndices hV) := by
  intro y
  obtain ⟨c,hc⟩ := δ.nonempty
  let a := fun v => (y v).property.some
  let t : Box δ := fun w => match w with
    | ⟨.inl v,_⟩ => (a v).val
    | ⟨.inr v,hv⟩ => project δ ⟨c,hc⟩ ⟨.inr v,hv⟩
  obtain ⟨b,hb⟩ := (boxEquiv hV δ).surjective t
  change project δ b = t at hb
  refine ⟨⟨R.component b,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩,?_⟩
  funext v
  apply Subtype.ext
  let w := (archPlace hV v).val
  have ha : OnComponent (project δ b w) (y v).val := by rw [hb]; exact (a v).property
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := ha
  change R.component b w = (y v).val
  rw [← R.component_eq (o := b) hx]
  exact he

def archEquiv : ↥R.represented ≃ ∀ v, RepresentedAt δ (archPlace hV v).val :=
  Equiv.ofBijective (R.archIndices hV) ⟨R.archIndices_injective hV,R.archIndices_surjective hV⟩

end DistributionBasis.RegularLifts

namespace RegularOrbit

/-- A local relation on components need only have an image on the
regular fibre. Distinct represented components must have disjoint images. -/
structure ArchMatching (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V)
    (δ : ζ.RegularStableClass V) where
  rel : ∀ v : InfinitePlace F, (G.localGroup (.inl v)).Index → (G.localGroup (.inl v)).Index → Prop
  separate : ∀ v (i j k : RepresentedAt δ (archPlace hV v).val),
    rel v i.val k.val → rel v j.val k.val → i.val = j.val
  image : ∀ v p, Occurs δ (archPlace hV v).val p →
    ∃ q, RegularAt W (archPlace hV v).val q ∧ GeometricAt (M := G) (archPlace hV v).val p q ∧
      rel v p.1 q.1

namespace ArchMatching

variable {hV} (A : ArchMatching hV δ)

def relates (x y : G.Points V) : Prop :=
  ∀ v, A.rel v (x.1 (archPlace hV v).val) (y.1 (archPlace hV v).val)

/-- It suffices that an injective change of local indices preserve
representability of the geometric class before quotienting by the centre. -/
def ofMap (u : ∀ v : InfinitePlace F, (G.localGroup (.inl v)).Index → (G.localGroup (.inl v)).Index)
    (hu : ∀ v, Function.Injective (u v))
    (lift : ∀ v p, Occurs δ (archPlace hV v).val p →
      ∃ q, RegularAt W (archPlace hV v).val q ∧
        GeometricAt (M := G) (archPlace hV v).val p q ∧ u v p.1 = q.1) :
    ArchMatching hV δ where
  rel v i j := u v i = j
  separate v _ _ _ h h' := hu v (h.trans h'.symm)
  image := lift

/-- The graph of the identity works without any change of component. -/
def diagonal (hV : ∀ v : InfinitePlace F, Sum.inl v ∈ V) (δ : ζ.RegularStableClass V) :
    ArchMatching hV δ :=
  ofMap (fun _ => id) (fun _ => Function.injective_id) fun _ p hp => by
    obtain ⟨q,he,hr,hg⟩ := (represented_iff_geometric hV hp p.1).mp hp.component
    exact ⟨q,hr,hg,he.symm⟩

variable (R : DistributionBasis.RegularLifts δ)

theorem exists_partner (i : ↥R.represented) :
    ∃ j : ↥R.represented, A.relates (R.pointOf i) (R.pointOf j) := by
  choose q hr hg h using fun v => A.image v _ (R.pointOf_occurs i (archPlace hV v).val)
  let k : ∀ v, RepresentedAt δ (archPlace hV v).val := fun v =>
    ⟨(q v).1,(Occurs.of_geometric hV (R.pointOf_occurs i _) (hr v) (hg v)).component⟩
  obtain ⟨j,hj⟩ := R.archIndices_surjective hV k
  refine ⟨j,fun v => ?_⟩
  rw [R.pointOf_index j]
  have he : j.val (archPlace hV v).val = (q v).1 := congrArg Subtype.val (congrFun hj v)
  rw [he]
  exact h v

theorem exists_perm :
    ∃ σ : Equiv.Perm ↥R.represented, ∀ i, A.relates (R.pointOf i) (R.pointOf (σ i)) := by
  choose σ hσ using A.exists_partner R
  have hi : Function.Injective σ := by
    intro i j he
    apply R.archIndices_injective hV
    funext v
    apply Subtype.ext
    have h := hσ i v
    have h' := hσ j v
    rw [he,R.pointOf_index,R.pointOf_index] at h
    rw [R.pointOf_index,R.pointOf_index] at h'
    exact A.separate v (R.archIndices hV i v) (R.archIndices hV j v)
      (R.archIndices hV (σ j) v) h h'
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),hσ⟩

end ArchMatching
end RegularOrbit

namespace HaarFamily

variable {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} {P : HaarFamily W V} {frame : V → HaarFrame.{0}}
    {hζ : ζ.IsUnitary} {N : D.RegularNormalization}
    {f g : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest f} {J' : (P.measuredPlaces K frame hζ).JointTest g}
    {s t : T.space}

theorem mixedPair_of_matching (A : ArchMatching T.arch δ)
    (h : ∀ i j, A.relates ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf j) →
      MixedDescent J J' T.arch δ ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf j))
    (hf : (P.measuredPlaces K frame hζ).restrictHeight f ∈ T.space)
    (hg : (P.measuredPlaces K frame hζ).restrictHeight g ∈ T.space)
    (hs : s - ⟨_,hf⟩ ∈ D.stablyNull) (ht : t - ⟨_,hg⟩ ∈ D.stablyNull) :
    P.MixedPair K frame hζ N δ s t := by
  obtain ⟨σ,hσ⟩ := A.exists_perm (N.lifts δ)
  exact ⟨f,g,J,J',hf,hg,σ,fun i => h i _ (hσ i),hs,ht⟩

theorem sub_mem_descentSpan_of_matching (A : ArchMatching T.arch δ)
    (h : ∀ i j, A.relates ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf j) →
      CommonDescent J J' T.arch δ ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf j))
    (hf : (P.measuredPlaces K frame hζ).restrictHeight f ∈ T.space)
    (hg : (P.measuredPlaces K frame hζ).restrictHeight g ∈ T.space)
    (hs : s - ⟨_,hf⟩ ∈ D.stablyNull) (ht : t - ⟨_,hg⟩ ∈ D.stablyNull) :
    s - t ∈ P.descentSpan K frame hζ N δ := by
  obtain ⟨σ,hσ⟩ := A.exists_perm (N.lifts δ)
  exact sub_mem_descentSpan σ (fun i => h i _ (hσ i)) hf hg hs ht

end HaarFamily

end Langlands.Stabilization.Geometric
