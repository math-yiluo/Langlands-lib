import Langlands.Representation.CuspidalInduction.SplitCoordinate
import Langlands.Representation.Twist.Definitions

/-! The genuine scalar character of the full inverse image in A.4.
No primeness restriction on the order of the finite central kernel. -/
noncomputable section
namespace CuspidalInduction.Cover.SectionAt
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
variable {G E T : Type*} [Group G] [Group E] [TopologicalSpace G] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G} (j : SectionAt q K)
    (ext : Extension q) (χ : q.ker →* κˣ)

def weight (x : T) : (K x).comap q →* κˣ := χ.comp (j.kernelCoordinate ext x)

theorem weight_value {x : T} (e : (K x).comap q) (z : q.ker) (a : K x)
    (eq : e.val = z.val * j.lift x a) : j.weight ext χ x e = χ z :=
  congrArg χ (j.coordinate_eq e z a eq)

theorem weight_conj {x y : T} (a : (K x).comap q) (b : (K y).comap q)
    (u : E) (eq : b.val = u * a.val * u⁻¹) : j.weight ext χ y b = j.weight ext χ x a :=
  congrArg χ (j.coordinate_conjugate ext a b u eq)

theorem weight_overlap {x y : T} (a : (K x).comap q) (b : (K y).comap q)
    (eq : b.val = a.val) : j.weight ext χ y b = j.weight ext χ x a :=
  j.weight_conj ext χ a b 1 (by simpa using eq)

theorem weight_one {x : T} (a : (K x).comap q) (ha : a.val ∈ j.image) :
    j.weight ext χ x a = 1 := by
  have e := j.unique ha (down q (K x) a) rfl
  rw [j.weight_value ext χ a 1 (down q (K x) a) (by rw [Subgroup.coe_one,one_mul,e]),map_one]

theorem weight_ker (inj : Function.Injective χ) (x : T) :
    (j.weight ext χ x).ker = (j.lift x).range.subgroupOf ((K x).comap q) := by
  ext a
  rw [MonoidHom.mem_ker]
  change χ (j.coordinate x a) = 1 ↔ a.val ∈ (j.lift x).range
  rw [← map_one χ,inj.eq_iff,j.coordinate_one]

theorem weight_irred (x : T) :
    (characterRepresentation (j.weight ext χ x)).IsIrreducible :=
  { exists_pair_ne := ⟨⊥, ⊤, fun e => (bot_ne_top : (⊥ : Submodule κ κ) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule e)⟩
    eq_bot_or_eq_top := fun U => (eq_bot_or_eq_top U.toSubmodule).imp
      (fun h => Subrepresentation.ext h) (fun h => Subrepresentation.ext h) }

theorem weight_smooth [IsTopologicalGroup E] [T2Space E] (x : T) :
    IsSmooth (characterRepresentation (j.weight ext χ x)) := by
  have : Finite q.ker := ext.finite.to_subtype
  let f := j.kernelCoordinate ext x
  have op : IsOpen (f.ker : Set ((K x).comap q)) :=
    (isOpen_discrete ({1} : Set q.ker)).preimage (j.continuous_coordinate ext x)
  intro c
  refine ⟨⟨f.ker,op⟩,?_⟩
  intro a
  have h : f a.val = 1 := MonoidHom.mem_ker.mp a.property
  change (χ (f a.val) : κ) * c = c
  rw [h,map_one,Units.val_one,one_mul]

end CuspidalInduction.Cover.SectionAt
