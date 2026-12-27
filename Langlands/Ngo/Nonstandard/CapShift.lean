import Langlands.Ngo.Nonstandard.CapCycles
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-! # Shifting the acting complex in a cap pairing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex

namespace Langlands.Ngo.Nonstandard.CapCycles

variable {C : Type u} [Category.{v} C] [Abelian C] (P : CochainComplex C ℤ)
    (a i i' : ℤ) (hi : a + i = i')

/-- Identify the cocycles of a shifted cochain complex with the original cocycles. -/
def shiftCycles : (P⟦a⟧).cycles i ⟶ P.cycles i' :=
  ShortComplex.cyclesMap ((CochainComplex.shiftShortComplexFunctorIso C a i i' hi).hom.app P)

@[reassoc]
theorem shiftCycles_i : shiftCycles P a i i' hi ≫ P.iCycles i' =
    (P⟦a⟧).iCycles i ≫ (P.shiftFunctorObjXIso a i i' (by omega)).hom :=
  ShortComplex.cyclesMap_i ((CochainComplex.shiftShortComplexFunctorIso C a i i' hi).hom.app P)

local notation "F" => HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0

@[reassoc]
theorem shiftCycles_π : shiftCycles P a i i' hi ≫ P.homologyπ i' =
    (P⟦a⟧).homologyπ i ≫ ((F).shiftIso a i i' hi).hom.app P := by
  change _ = _ ≫ (CochainComplex.ShiftSequence.shiftIso C a i i' hi).hom.app P
  rw [CochainComplex.ShiftSequence.shiftIso_hom_app]
  exact (ShortComplex.homologyπ_naturality _).symm

variable [IsGrothendieckAbelian.{v} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalClosed C] [BraidedCategory C] (K : CochainComplex C ℤ)
    (j n n' : ℤ) (h : i + j = n) (hn : a + n = n')

/-- The first-variable shift constraint expressed with the tensor product. -/
def shiftTensor : P⟦a⟧ ⊗ K ⟶ (P ⊗ K)⟦a⟧ :=
  (CochainComplex.mapBifunctorShift₁Iso P K (curriedTensor C) a).hom

local notation "σ" => shiftTensor P a K

private theorem shift_component :
    ιTensorObj (P⟦a⟧) K i j n h ≫ (σ).f n ≫ ((P ⊗ K).shiftFunctorObjXIso a n n' (by omega)).hom =
      (P.shiftFunctorObjXIso a i i' (by omega)).hom ▷ K.X j ≫ ιTensorObj P K i' j n' (by omega) := by
  have eq : ιTensorObj (P⟦a⟧) K i j n h ≫ (σ).f n =
      (P.shiftFunctorObjXIso a i i' (by omega)).hom ▷ K.X j ≫ ιTensorObj P K i' j n' (by omega) ≫
      ((P ⊗ K).shiftFunctorObjXIso a n n' (by omega)).inv :=
    CochainComplex.ι_mapBifunctorShift₁Iso_hom_f P K (curriedTensor C) a i j n h i' n'
      (by omega) (by omega)
  rw [← Category.assoc, eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem cycles_shift :
    cycles (P⟦a⟧) K i j n h ≫ cyclesMap σ n ≫ shiftCycles (P ⊗ K) a n n' hn =
      shiftCycles P a i i' hi ▷ K.cycles j ≫ cycles P K i' j n' (by omega) := by
  apply (cancel_mono ((P ⊗ K).iCycles n')).mp
  rw [Category.assoc, Category.assoc, shiftCycles_i, cyclesMap_i_assoc, cycles_i_assoc,
    shift_component P a i i' hi K j n n' h hn, tensorHom_comp_whiskerRight_assoc,
    Category.assoc, cycles_i, whiskerRight_comp_tensorHom_assoc, shiftCycles_i]

/-- Shifting the left input shifts the output of the cohomology product by the same amount. -/
@[reassoc]
theorem product_shift :
    product (P⟦a⟧) K i j n h ≫ homologyMap σ n ≫ ((F).shiftIso a n n' hn).hom.app (P ⊗ K) =
      ((F).shiftIso a i i' hi).hom.app P ▷ K.homology j ≫ product P K i' j n' (by omega) := by
  apply CapCycles.ext
  rw [product_π_assoc, homologyπ_naturality_assoc, ← shiftCycles_π,
    cycles_shift_assoc P a i i' hi K j n n' h hn, tensorHom_comp_whiskerRight_assoc,
    ← shiftCycles_π, ← whiskerRight_comp_tensorHom_assoc, product_π]

end Langlands.Ngo.Nonstandard.CapCycles
