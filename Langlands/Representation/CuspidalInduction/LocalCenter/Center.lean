import Langlands.Representation.CuspidalInduction.LocalCenter.Action
import Langlands.Representation.CuspidalInduction.Blocks
import Langlands.Representation.Compact.ProPOrder
import Mathlib.CategoryTheory.Center.Linear

/-! The center of the category of smooth modules. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact
universe uk u
variable {κ : Type uk} [Field κ] {K : Type u} [Group K] [TopologicalSpace K]
  {T N : S κ K}

abbrev Classes (κ : Type uk) [Field κ] (K : Type u) [Group K] [TopologicalSpace K] :=
  IrreducibleIsoClass.{uk,u,max u uk} κ K

def Sel.classes (e : Sel κ K) : Set (Classes κ K) :=
  {c | ∃ (M : S κ K) (i : M.IsIrreducible), e.keep M ∧ irreducibleIsoClass M i = c}

theorem Sel.mem_classes (e : Sel κ K) (i : T.IsIrreducible) :
    irreducibleIsoClass T i ∈ e.classes ↔ e.keep T := by
  refine ⟨?_,fun t => ⟨T,i,t,rfl⟩⟩
  rintro ⟨M,j,m,eq⟩
  obtain ⟨a⟩ := (irreducibleIsoClass_eq_iff j i).mp eq
  exact e.iso a m

def selections : Sel κ K ≃o Set (Classes κ K) where
  toFun := Sel.classes
  invFun A := {
    keep M := ∃ i : M.IsIrreducible, irreducibleIsoClass M i ∈ A
    simple := fun m => m.choose
    iso := by
      rintro M N a ⟨i,t⟩
      refine ⟨isIrreducible_of_iso a i,?_⟩
      rwa [← (irreducibleIsoClass_eq_iff i _).mpr ⟨a⟩] }
  left_inv e := Sel.ext fun T =>
    ⟨fun ⟨i,t⟩ => (e.mem_classes i).mp t,fun t => ⟨e.simple t,(e.mem_classes _).mpr t⟩⟩
  right_inv A := by
    apply Set.ext
    intro c
    obtain ⟨M,i,rfl⟩ := IrreducibleIsoClass.exists_eq c
    rw [Sel.mem_classes _ i]
    exact ⟨fun ⟨_,t⟩ => t,fun t => ⟨i,t⟩⟩
  map_rel_iff' := by
    intro e f
    constructor
    · intro h T t
      exact (f.mem_classes (e.simple t)).mp (h ((e.mem_classes _).mpr t))
    rintro h _ ⟨T,i,t,rfl⟩
    exact (f.mem_classes i).mpr (h t)

theorem Sel.finite_iff (e : Sel κ K) : e.Finite ↔ e.classes.Finite := by
  constructor
  · rintro ⟨A,ha,w⟩
    let B := {M ∈ A | M.IsIrreducible}
    have hb : B.Finite := ha.subset fun _ h => h.1
    let _ := hb.fintype
    apply (Set.finite_range (fun M : B => irreducibleIsoClass M.val M.property.2)).subset
    rintro _ ⟨T,i,t,rfl⟩
    obtain ⟨M,m,⟨a⟩⟩ := w t
    exact ⟨⟨M,m,isIrreducible_of_iso a.symm i⟩,(irreducibleIsoClass_eq_iff _ _).mpr ⟨a⟩⟩
  intro h
  let _ := h.fintype
  choose M i hm using fun c : e.classes => IrreducibleIsoClass.exists_eq c.val
  refine ⟨Set.range M,Set.finite_range _,fun T t => ?_⟩
  let c : e.classes := ⟨_,(e.mem_classes (e.simple t)).mpr t⟩
  exact ⟨M c,⟨c,rfl⟩,(irreducibleIsoClass_eq_iff (i c) (e.simple t)).mp (hm c)⟩

abbrev Z (κ : Type uk) [Field κ] (K : Type u) [Group K] [TopologicalSpace K] :=
  CatCenter (S κ K)

abbrev value (z : Z κ K) (T : S κ K) : Module.End κ T := (hom (z.app T)).toLinearMap

theorem natural (z : Z κ K) (f : T ⟶ N) (x : T) :
    hom f (value z T x) = value z N (hom f x) :=
  congrArg (fun g : T ⟶ N => hom g x) (z.naturality f).symm

theorem center_ext {z w : Z κ K} (h : ∀ (N : S κ K) (x : N), value z N x = value w N x) :
    z = w := CatCenter.ext _ _ fun N => Langlands.Parahoric.Coefficients.hom_ext (h N)

theorem value_mul (z w : Z κ K) (T : S κ K) (x : T) :
    value (z * w) T x = value z T (value w T x) := rfl

theorem value_add (z w : Z κ K) (T : S κ K) (x : T) :
    value (z + w) T x = value z T x + value w T x := rfl

theorem value_sub (z w : Z κ K) (T : S κ K) (x : T) :
    value (z - w) T x = value z T x - value w T x := rfl

def selectedBy (z : Z κ K) : Sel κ K where
  keep M := M.IsIrreducible ∧ ∀ x, value z M x = x
  simple h := h.1
  iso := by
    rintro M N a ⟨i,t⟩
    refine ⟨isIrreducible_of_iso a i,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := (equivOfIso a).toLinearEquiv.surjective y
    exact (natural z a.hom x).symm.trans (congrArg (hom a.hom) (t x))

theorem value_rejected {z : Z κ K} (hz : IsIdempotentElem z) (i : T.IsIrreducible)
    (n : ¬ (selectedBy z).keep T) (x : T) : value z T x = 0 := by
  let _ : T.representation.IsIrreducible := i
  rcases _root_.Representation.IsIrreducible.injective_or_eq_zero (hom (z.app T)) with inj | zero
  · exact (n ⟨i,fun y => inj (congrArg (fun w : Z κ K => value w T y) hz.eq)⟩).elim
  change hom (z.app T) x = 0
  rw [zero]
  rfl

variable [IsTopologicalGroup K] [CompactSpace K] (uK : InvertibleProOrder κ K)

include uK in
theorem simple_ext {z w : Z κ K} (h : ∀ T : S κ K, T.IsIrreducible → ∀ x : T,
    value z T x = value w T x) : z = w := by
  apply CatCenter.ext
  intro N
  apply Langlands.Parahoric.Coefficients.hom_ext
  suffices a : value z N = value w N from LinearMap.congr_fun a
  apply Components.ext N uK
  intro T i f x
  rw [← natural, ← natural, h T i]

def Sel.center (e : Sel κ K) : Z κ K := .of {
  app N := Components.arrow (e.central uK N).equivariant
  naturality := fun _ _ f => Langlands.Parahoric.Coefficients.hom_ext fun x =>
    ((e.selector uK).compatible f x).symm }

theorem Sel.center_idem (e : Sel κ K) : IsIdempotentElem (e.center uK) :=
  center_ext fun N x => (e.central uK N).idem x

theorem Sel.center_yes (e : Sel κ K) (t : e.keep T) (x : T) :
    value (e.center uK) T x = x := (e.selector uK).yes T (e.simple t) t x

theorem Sel.center_no (e : Sel κ K) (i : T.IsIrreducible) (t : ¬ e.keep T) (x : T) :
    value (e.center uK) T x = 0 := (e.selector uK).no T i t x

theorem Sel.selected_center (e : Sel κ K) : selectedBy (e.center uK) = e := by
  apply Sel.ext
  intro T
  refine ⟨fun k => ?_,fun t => ⟨e.simple t,e.center_yes uK t⟩⟩
  let _ := Blocks.nontrivial k.1
  obtain ⟨x,nz⟩ := exists_ne (0 : T)
  exact by_contra fun nt => nz ((k.2 x).symm.trans (e.center_no uK k.1 nt x))

theorem center_selected {z : Z κ K} (hz : IsIdempotentElem z) : (selectedBy z).center uK = z := by
  apply simple_ext uK
  intro T i x
  by_cases t : (selectedBy z).keep T
  · exact ((selectedBy z).center_yes uK t x).trans (t.2 x).symm
  exact ((selectedBy z).center_no uK i t x).trans (value_rejected hz i t x).symm

def idempotents : Sel κ K ≃ {z : Z κ K // IsIdempotentElem z} where
  toFun e := ⟨e.center uK,e.center_idem uK⟩
  invFun z := selectedBy z.val
  left_inv e := e.selected_center uK
  right_inv z := Subtype.ext (center_selected uK z.property)

def proPIdempotents {p : ℕ} (pgroup : ∀ N : OpenNormalSubgroup K, IsPGroup p (K ⧸ N.toSubgroup))
    (hp : (p : κ) ≠ 0) : Set (Classes κ K) ≃ {z : Z κ K // IsIdempotentElem z} :=
  selections.toEquiv.symm.trans
    (idempotents (InvertibleProOrder.of_isPGroup_quotients pgroup (isUnit_iff_ne_zero.mpr hp)))

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem value_central {z : Z κ K} (hz : IsIdempotentElem z) (N : S κ K) :
    Central N.representation (value z N) where
  equivariant g x := (hom (z.app N)).isIntertwining _ _ g x
  idem x := congrArg (fun w => value w N x) hz.eq
  commutes _ h x := (natural z (Components.arrow h) x).symm

namespace Sel
variable (e f : Sel κ K)

theorem center_range (N : S κ K) : (value (e.center uK) N).range = Components.part e.keep N :=
  e.range uK N

theorem center_unique {z : Z κ K} (hz : IsIdempotentElem z)
    (range : ∀ N : S κ K, (value z N).range = Components.part e.keep N) : z = e.center uK :=
  center_ext fun N => LinearMap.congr_fun ((value_central hz N).unique (e.central uK N)
    ((range N).trans (e.range uK N).symm))

theorem center_injective : Function.Injective (fun a : Sel κ K => a.center uK) :=
  fun _ _ h => (idempotents uK).injective (Subtype.ext h)

theorem center_bot : (⊥ : Sel κ K).center uK = 0 :=
  simple_ext uK fun _ i x => center_no uK ⊥ i (fun t => t) x

theorem center_top : (⊤ : Sel κ K).center uK = 1 :=
  simple_ext uK fun _ i x => center_yes uK ⊤ i x

theorem center_inf : (e ⊓ f).center uK = e.center uK * f.center uK := by
  apply simple_ext uK
  intro T i x
  rw [value_mul]
  by_cases b : f.keep T
  · rw [f.center_yes uK b]
    by_cases a : e.keep T
    · rw [e.center_yes uK a, (e ⊓ f).center_yes uK ⟨a,b⟩]
    rw [e.center_no uK i a, (e ⊓ f).center_no uK i (fun k => a k.1)]
  rw [f.center_no uK i b, map_zero, (e ⊓ f).center_no uK i (fun k => b k.2)]

theorem center_sup : (e ⊔ f).center uK = e.center uK + f.center uK - e.center uK * f.center uK := by
  apply simple_ext uK
  intro T i x
  rw [value_sub, value_add, value_mul]
  by_cases b : f.keep T
  · rw [f.center_yes uK b, (e ⊔ f).center_yes uK (Or.inr b), add_comm, add_sub_cancel_right]
  rw [f.center_no uK i b, map_zero, add_zero, sub_zero]
  by_cases a : e.keep T
  · rw [e.center_yes uK a, (e ⊔ f).center_yes uK (Or.inl a)]
  rw [e.center_no uK i a, (e ⊔ f).center_no uK i (fun k => k.elim a b)]

theorem le_iff_center : e ≤ f ↔ e.center uK * f.center uK = e.center uK := by
  rw [← center_inf, (center_injective uK).eq_iff, inf_eq_left]

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem Finite.sup {e f : Sel κ K} (a : e.Finite) (b : f.Finite) : (e ⊔ f).Finite := by
  obtain ⟨A,ha,p⟩ := a
  obtain ⟨B,hb,q⟩ := b
  refine ⟨A ∪ B,ha.union hb,?_⟩
  rintro T (t|t)
  · obtain ⟨M,h,i⟩ := p t
    exact ⟨M,Or.inl h,i⟩
  obtain ⟨M,h,i⟩ := q t
  exact ⟨M,Or.inr h,i⟩

end Sel
end CuspidalInduction.LocalCenter
