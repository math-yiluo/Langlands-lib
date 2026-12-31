import Langlands.Stabilization.Geometric.FullStableGerms
import Langlands.Stabilization.Geometric.FrameCentralizer

/-! # Assembly of regular stable classes from finite local fibres -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Filter Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u t
namespace Langlands.Stabilization.Geometric
open GeometricTests RegularOrbit StableShift LeviMeasuredPlaces

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {P : HaarFamily W V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {i : V} {p q r : (M.localGroup i.val).toMultipleGroup.points}

theorem RegularOrbit.RelatedAt.trans (hp : RelatedAt W i p q) (hq : RelatedAt W i q r) :
    RelatedAt W i p r := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  exact ⟨a * b,Rel.trans (Z := W.localTorus i.val) (x := p) (y := q) (z := r) ha hb⟩

namespace HaarFamily

variable (a : P.Fibre i) {x : M.Points V} {c : ζ.OrbitalClass V}

include hV in
theorem Fibre.hits_iff (hx : x ∈ c.val) :
    (∃ b, a.x b ∈ projection i c) ↔ RelatedAt W i a.point (atPlace i x) := by
  constructor
  · rintro ⟨b,hb⟩
    have h : RelatedAt W i a.point (a.x b) :=
      ⟨1,Rel.one (Z := W.localTorus i.val) (x := a.point) (y := a.x b) (a.reps.geometric b)⟩
    apply h.trans
    rw [projection_eq hV i hx] at hb
    obtain ⟨z,g,hg⟩ := hb
    rw [hg]
    exact ⟨z,Rel.of_conj _ _ _ g z⟩
  rintro ⟨z,hz⟩
  let u : (M.localGroup i.val).toMultipleGroup.points :=
    ⟨x.1 i,rationalPoints.map ((W.localTorus i.val).embed (x.1 i)) z * x.2 i⟩
  have hg : GeometricAt (M := M) i a.point u := hz
  have hu : RegularAt W i u := a.regular.of_related
    (related_symm ⟨1,Rel.one (Z := W.localTorus i.val) (x := a.point) (y := u) hg⟩)
  have hm : u ∈ projection i c := by
    rw [projection_eq hV i hx]
    exact ⟨z,1,by simp [u,atPlace]⟩
  obtain ⟨b,g,he⟩ := a.reps.covers u hu hg
  refine ⟨b,?_⟩
  obtain ⟨y,hy,hyu⟩ := hm
  rw [projection_eq hV i hy,hyu,he]
  refine ⟨1,g⁻¹,?_⟩
  simp [MulAut.conj_apply,mul_assoc]

variable (R : ∀ i, P.Fibre i)

/-- Ordinary classes meeting the given representatives modulo central translation. -/
def fibreOrbits (ζ : W.Character) (R : ∀ i, P.Fibre i) : Set (ζ.OrbitalClass V) :=
  {d | ∀ i, ∃ b, (R i).x b ∈ projection i d}

include hV in
theorem fibreOrbits_finite : (fibreOrbits ζ R).Finite := by
  choose code hc using fun (d : ↥(fibreOrbits ζ R)) i => d.property i
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  ext z
  rw [mem_iff hV,mem_iff hV]
  refine forall_congr' fun i => ?_
  have he : (R i).x (code a i) ∈ projection i b.val := by rw [h]; exact hc b i
  rw [projection_eq_of_mem hV i (hc a i) he]

include hV in
theorem fibreOrbits_iff (hx : x ∈ c.val) : c ∈ fibreOrbits ζ R ↔ W.StableRelated (fibrePoint R) x :=
  forall_congr' fun i => (R i).hits_iff hV hx

private theorem fibreFinset_iff (hx : x ∈ c.val) :
    c ∈ (fibreOrbits_finite (ζ := ζ) hV R).toFinset ↔ W.StableRelated (fibrePoint R) x :=
  (fibreOrbits_finite (ζ := ζ) hV R).mem_toFinset.trans (fibreOrbits_iff hV R hx)

variable (ζ) (hd : (fibrePoint R).2 ∈ W.domain V (fibrePoint R).1)

/-- The complete regular stable class obtained from a tuple on central height. -/
def assembleFibre (hd : (fibrePoint R).2 ∈ W.domain V (fibrePoint R).1) : ζ.RegularStableClass V where
  orbits := (fibreOrbits_finite (ζ := ζ) hV R).toFinset
  nonempty := by
    have h : W.RegularModTorus (fibrePoint R) := fun i => (R i).regular
    obtain ⟨b,hb⟩ := h.exists_class hd ζ
    refine ⟨b,(fibreFinset_iff hV R hb).mpr ?_⟩
    exact fun i => ⟨1,Rel.refl (W.localTorus i.val) (R i).point⟩
  regular := by
    intro b hb y hy i
    have h := (fibreFinset_iff hV R hy).mp hb
    exact (R i).regular.of_related (q := atPlace i y) (related_symm (p := (R i).point) (h i))
  related := by
    intro b hb y hy d hd' z hz i
    have h : RelatedAt W i (R i).point (atPlace i y) :=
      (fibreFinset_iff hV R hy).mp hb i
    exact (related_symm h).trans (r := atPlace i z) ((fibreFinset_iff hV R hz).mp hd' i)
  complete := by
    intro b hb y hy d z hz he
    apply (fibreFinset_iff hV R hz).mpr
    intro i
    have h : RelatedAt W i (R i).point (atPlace i y) :=
      (fibreFinset_iff hV R hy).mp hb i
    exact h.trans (r := atPlace i z) (he i)

theorem assembleFibre_occurs (i : V) : Occurs (assembleFibre ζ hV R hd) i (R i).point := by
  have h : W.RegularModTorus (fibrePoint R) := fun j => (R j).regular
  obtain ⟨b,hb⟩ := h.exists_class hd ζ
  refine ⟨b,(fibreFinset_iff hV R hb).mpr ?_,fibrePoint R,hb,rfl⟩
  exact fun j => ⟨1,Rel.refl (W.localTorus j.val) (R j).point⟩

include hV in
theorem jointFibre_iff_height : JointFibre ζ R ↔ (fibrePoint R).2 ∈ W.domain V (fibrePoint R).1 :=
  ⟨fun h => ((jointFibre_iff hV R).mp h).1,
   fun h => ⟨assembleFibre ζ hV R h,assembleFibre_occurs ζ hV R h⟩⟩

theorem eventually_jointFibre_of_level (L : ∀ i, Filter (P.Fibre i)) (k : M.Index)
    (base : W.domain V (M.indices V k))
    (hl : ∀ i, ∀ᶠ r in L i, FibreLevel k base i r) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    ∀ᶠ r in Filter.pi L, JointFibre ζ r :=
  (eventually_pi hl).mono fun r hr =>
    (jointFibre_iff_height ζ hV r).mpr (fibre_domain hV r k base hr)

end HaarFamily
end Langlands.Stabilization.Geometric
