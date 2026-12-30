import Langlands.Stabilization.Geometric.OriginalWeylOrbits
import Langlands.Stabilization.Geometric.GlobalFlagCosets

/-! # A common Weyl family for Levi data and global extensions -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {S : Finset (Place F)}
    {q : FinitePlace F}

namespace ArithmeticRow.Inclusion

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

variable {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m} (ι : J.Inclusion)

/-- Simultaneous conjugacy of the pairs after transporting their Levi
marks recovers the same global extension class. -/
theorem same_class {i j : ι.Classes} (x : ι.Aut i) (y : ι.Aut j)
    (t : J.ambientL.dual) (hg : (ι.selected i).val.move t.val = (ι.selected j).val)
    (hm : (ι.mark.move x.val).move t.val = ι.mark.move y.val) : i = j := by
  let u : ComplexGL J.ambientL.n := x.val
  let v : ComplexGL J.ambientL.n := y.val
  have he : ι.mark.move (v⁻¹ * (t.val * u)) = ι.mark := by
    rw [ExtensionMark.move_mul,ExtensionMark.move_mul]
    change ((ι.mark.move x.val).move t.val).move v⁻¹ = _
    rw [hm]
    change (ι.mark.move v).move v⁻¹ = _
    rw [← ExtensionMark.move_mul,inv_mul_cancel,ExtensionMark.move_one]
  let z : ι.stabilizer := ⟨v⁻¹ * (t.val * u),J.ambientL.dual.mul_mem
    (J.ambientL.dual.inv_mem y.property.1) (J.ambientL.dual.mul_mem t.property x.property.1),he⟩
  refine Eq.trans ?_ (ι.classify_selected j)
  symm
  refine (ι.classify_eq _ _).mpr ⟨z,?_⟩
  change (ι.selected i).val.move (v⁻¹ * (t.val * u)) = _
  rw [ExtensionMark.move_mul,ExtensionMark.move_mul]
  exact (congrArg (fun r => (r.move t.val).move v⁻¹) (ι.fixed_by_aut i x)).trans
    ((congrArg (fun r => r.move v⁻¹) hg).trans (ι.fixed_by_aut j y⁻¹))

end ArithmeticRow.Inclusion

namespace CoefficientCase.StableLevel.LeviLists.Original

variable {R : StableLevel A p S} {Y : R.LeviLists} {D : Y.Original}
    {b : D.Classes}

/-- A global extension enumeration and Weyl data at a representative
of the original Weyl quotient. -/
structure Relative.Row (P : D.Relative b) (q : FinitePlace F) where
  U : UnramifiedLeviSystem.{0,0,0}
  a : U.Pair
  m : U.Datum a
  J : ArithmeticRow A (R.L.groupAt P.base.1) q U a m
  ι : J.Inclusion
  list : ι.Enumeration (U.Ext a m)
  [outer : Finite ι.Outer]
  [prime : ∀ g : ι.Classes, Finite (ι.datum g).datum.Out]
  T : ι.WeylData P.ambient

attribute [instance] Relative.Row.outer Relative.Row.prime

variable {P : D.Relative b}

theorem Relative.Row.finite (Z : P.Row q) : Finite Z.ι.Classes := by
  have : Finite Z.ι.Extension := Finite.of_surjective _ Z.list.lookup.surjective
  exact Finite.of_surjective Z.ι.classify fun i => ⟨_,Z.ι.classify_selected i⟩

/-- For equal flag positions one can compare the underlying Levi data by
Weyl transport and the two marked pairs by simultaneous conjugacy. -/
structure Comparison (D : Y.Original) (q : FinitePlace F) (Q : Type) where
  relative : ∀ b, D.Relative b
  row : ∀ b, (relative b).Row q
  marks : ∀ b g, (row b).T.LeviMarks g Q
  original : ∀ b c i j x y, (marks b i).index x = (marks c j).index y →
    ∃ w : D.W, w • b.out = c.out
  simultaneous : ∀ b i j x y, (marks b i).index x = (marks b j).index y →
    ∃ t : (row b).J.ambientL.dual, ((row b).ι.selected i).val.move t.val =
      ((row b).ι.selected j).val ∧
      ((row b).ι.mark.move ((marks b i).rep x).val).move t.val =
        (row b).ι.mark.move ((marks b j).rep y).val

namespace Comparison

variable {Q : Type} (C : D.Comparison q Q)

def family : LeviOrbitFamily where
  Class := D.Classes
  finite := @Fintype.ofFinite _ D.classes_finite
  Label _ := Unit
  label _ := ()
  Over b := (C.row b).ι.Classes
  overFinite b := @Fintype.ofFinite _ (C.row b).finite
  inner b := (C.relative b).inner
  ambient b := (C.relative b).ambient
  relative _ := MulEquiv.refl _
  pair b := (C.row b).T.pair
  common _ _ := rfl

theorem distinguish (b c : D.Classes) (i j x y)
    (h : (C.marks b i).index x = (C.marks c j).index y) :
    (⟨b,i⟩ : C.family.Extension) = ⟨c,j⟩ := by
  obtain ⟨w,hw⟩ := C.original b c i j x y h
  have he : b = c := (D.classify_move b w).symm.trans
    ((congrArg D.classify hw).trans (D.classify_out c))
  subst c
  obtain ⟨t,hg,hm⟩ := C.simultaneous b i j x y h
  have hi := (C.row b).ι.same_class ((C.marks b i).rep x) ((C.marks b j).rep y) t hg hm
  subst j
  rfl

def actions : C.family.Actions R.Position Q where
  levi b := (C.relative b).transport
  flag z := (C.marks z.1 z.2).flag
  separate := D.separate
  distinguish i j x y _ _ := C.distinguish i.1 j.1 i.2 j.2 x y

theorem product_range : Set.range C.actions.productIndex = Set.range (Y.old D.level) :=
  D.range_positions C.relative

theorem product_base (b : D.Classes) :
    C.actions.productIndex ⟨b,(C.family.productBase b).2⟩ = (C.relative b).base := rfl

theorem flag_at (z : C.family.GroupPositions) :
    ∃ x, C.actions.flagIndex z = (C.marks z.1.1 z.1.2).index x := by
  have h : C.actions.flagIndex z ∈ Set.range (C.marks z.1.1 z.1.2).flag.orbit.place :=
    ⟨(C.actions.flags.fibre z.1).translate z.2,rfl⟩
  rw [(C.marks z.1.1 z.1.2).range_flag] at h
  exact h.imp fun _ he => he.symm

theorem flag_mem (z : Q) : z ∈ Set.range C.actions.flagIndex ↔
    ∃ b i x, (C.marks b i).index x = z := by
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨x,hx⟩ := C.flag_at a
    exact ⟨a.1.1,a.1.2,x,hx.symm⟩
  · rintro ⟨b,i,x,rfl⟩
    rw [C.actions.flag_mem]
    exact ⟨⟨b,i⟩,x,⟨(C.row b).ι.projectAut i ((C.marks b i).rep x),rfl⟩,rfl⟩

end Comparison
end CoefficientCase.StableLevel.LeviLists.Original
end Langlands.Stabilization.Geometric
