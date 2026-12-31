import Langlands.Representation.CuspidalInduction.Central
/-! A universe-independent construction of the central idempotent on a
fully invariant subrepresentation. In a semisimple module a map into a
fully invariant submodule that kills it must be zero. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v w

section Ring
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    [IsSemisimpleModule R M]

theorem no_cross (W : Submodule R M) (inv : ∀ f : Module.End R M, ∀ x ∈ W, f x ∈ W)
    (A : Module.End R M) (toW : ∀ x, A x ∈ W) (zero : ∀ x ∈ W, A x = 0) (v : M) : A v = 0 := by
  obtain ⟨b,hb⟩ := IsSemisimpleModule.lifting_property A.rangeRestrict
    A.surjective_rangeRestrict (LinearMap.id : Module.End R A.range)
  obtain ⟨c,hc⟩ := IsSemisimpleModule.extension_property A.range.subtype
    A.range.injective_subtype b
  have e : c (A v) = b (A.rangeRestrict v) := LinearMap.congr_fun hc (A.rangeRestrict v)
  have eq : A (b (A.rangeRestrict v)) = A v :=
    congrArg Subtype.val (LinearMap.congr_fun hb (A.rangeRestrict v))
  rw [← e] at eq
  exact eq.symm.trans (zero _ (inv c _ (toW v)))

theorem ring_projection (W : Submodule R M)
    (inv : ∀ f : Module.End R M, ∀ x ∈ W, f x ∈ W) :
    ∃ p : Module.End R M, (∀ x, p x ∈ W) ∧ (∀ x ∈ W, p x = x) ∧
      ∀ f : Module.End R M, ∀ v, p (f v) = f (p v) := by
  obtain ⟨s,hs⟩ := IsSemisimpleModule.extension_property W.subtype W.injective_subtype
    (LinearMap.id : Module.End R W)
  let p := W.subtype.comp s
  have hp (x : M) : p x ∈ W := (s x).property
  have hf (x : M) (hx : x ∈ W) : p x = x := congrArg Subtype.val
    (LinearMap.congr_fun hs ⟨x,hx⟩)
  refine ⟨p,hp,hf,?_⟩
  intro f v
  let A := p.comp f - f.comp p
  apply sub_eq_zero.mp
  apply no_cross W inv A _ _ v
  · intro x
    exact W.sub_mem (hp _) (inv f _ (hp x))
  · intro x hx
    change p (f x) - f (p x) = 0
    rw [hf _ hx,hf _ (inv _ _ hx),sub_self]
end Ring

variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module κ V]
    {π : Representation κ G V} {W : Submodule κ V}

structure Full (π : Representation κ G V) (W : Submodule κ V) : Prop where
  stable : ∀ g, ∀ v ∈ W, π g v ∈ W
  all : ∀ T : Module.End κ V, CommutesWith π T → ∀ v ∈ W, T v ∈ W

theorem Central.full {P : Module.End κ V} (p : Central π P) : Full π P.range := by
  constructor
  · rintro g _ ⟨v,rfl⟩
    exact ⟨π g v,p.equivariant g v⟩
  rintro T h _ ⟨v,rfl⟩
  exact ⟨T v,p.commutes T h _⟩

namespace Full

theorem inf {Y : Submodule κ V} (h : Full π W) (k : Full π Y) : Full π (W ⊓ Y) :=
  ⟨fun g x hx => ⟨h.stable g x hx.1,k.stable g x hx.2⟩,
    fun T e x hx => ⟨h.all T e x hx.1,k.all T e x hx.2⟩⟩

theorem sum {I : Type w} {Y : I → Submodule κ V} (h : ∀ i, Full π (Y i)) :
    Full π (⨆ i, Y i) := by
  have go (f : Module.End κ V) (hf : ∀ i, ∀ x ∈ Y i, f x ∈ Y i) :
      ∀ x ∈ ⨆ i, Y i, f x ∈ ⨆ i, Y i := by
    suffices le : (⨆ i, Y i) ≤ (⨆ i, Y i).comap f from fun _ hx => le hx
    exact iSup_le fun i x hx => (le_iSup Y i) (hf i x hx)
  exact ⟨fun g => go _ (fun i => (h i).stable g),fun T e => go T (fun i => (h i).all T e)⟩

theorem exists_central [IsSemisimpleModule (MonoidAlgebra κ G) π.asModule] (h : Full π W) :
    ∃ p, Central π p ∧ p.range = W := by
  let U : Subrepresentation π := ⟨W,fun g _ hx => h.stable g _ hx⟩
  let eq := _root_.Representation.IntertwiningMap.equivLinearMapAsModule π π
  have inv : ∀ f : Module.End (MonoidAlgebra κ G) π.asModule, ∀ x ∈ U.asSubmodule,
      f x ∈ U.asSubmodule := by
    intro f x hx
    exact h.all (eq.symm f).toLinearMap (fun g => (eq.symm f).isIntertwining _ _ g) x hx
  obtain ⟨a,ha,hf,hc⟩ := ring_projection U.asSubmodule inv
  let p := eq.symm a
  refine ⟨p.toLinearMap,⟨fun g => p.isIntertwining _ _ g,fun x => hf _ (ha x),?_⟩,?_⟩
  · intro T ht x
    let t : π.IntertwiningMap π :=
      { toLinearMap := T, isIntertwining' g := LinearMap.ext (ht g) }
    exact hc (eq t) x
  · exact le_antisymm (by rintro _ ⟨x,rfl⟩; exact ha x) (fun v hv => ⟨v,hf v hv⟩)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (units : Compact.InvertibleProOrder κ G)
include units

theorem compact (smooth : IsSmooth π) (h : Full π W) : ∃ p, Central π p ∧ p.range = W := by
  let _ : IsSemisimpleModule (MonoidAlgebra κ G) π.asModule :=
    Compact.SmoothMaschke.isSemisimpleModule units π smooth
  exact h.exists_central

def projection (smooth : IsSmooth π) (h : Full π W) : Module.End κ V :=
  (h.compact units smooth).choose

theorem central (smooth : IsSmooth π) (h : Full π W) : Central π (h.projection units smooth) :=
  (h.compact units smooth).choose_spec.1

theorem range (smooth : IsSmooth π) (h : Full π W) : (h.projection units smooth).range = W :=
  (h.compact units smooth).choose_spec.2

end Full
end CuspidalInduction
