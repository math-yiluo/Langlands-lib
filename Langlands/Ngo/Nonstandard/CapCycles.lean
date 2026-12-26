import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategory
import Mathlib.CategoryTheory.Limits.Preserves.BifunctorCokernel

/-! # Cohomology pairings for tensor models of the cap product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

universe u v
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex

namespace Langlands.Ngo.Nonstandard.CapCycles

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{v} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  (P K : CochainComplex C ℤ) (i j n : ℤ) (h : i + j = n)

/-- Include the tensor of two cocycles as a cocycle in the total complex. -/
def cycles : P.cycles i ⊗ K.cycles j ⟶ (P ⊗ K).cycles n :=
  (P ⊗ K).liftCycles ((P.iCycles i ⊗ₘ K.iCycles j) ≫ ιTensorObj P K i j n h)
    (n + 1) (by simp) (by
      rw [Category.assoc, CochainComplex.ιTensorObj_d _ _ _ _ _ _ _ rfl,
        Preadditive.comp_add, Linear.comp_units_smul, tensorHom_comp_whiskerRight_assoc,
        tensorHom_comp_whiskerLeft_assoc, iCycles_d, iCycles_d]
      simp)

@[reassoc]
theorem cycles_i : cycles P K i j n h ≫ (P ⊗ K).iCycles n =
    (P.iCycles i ⊗ₘ K.iCycles j) ≫ ιTensorObj P K i j n h :=
  liftCycles_i _ _ _ _ _

private theorem boundary_left (a : ℤ) (ha : a + 1 = i) :
    P.toCycles a i ▷ K.cycles j ≫ cycles P K i j n h ≫ (P ⊗ K).homologyπ n = 0 := by
  subst i
  let z := (P.X a ◁ K.iCycles j) ≫ ιTensorObj P K a j (n - 1) (by omega)
  have e : P.toCycles a (a + 1) ▷ K.cycles j ≫ cycles P K (a + 1) j n h =
      z ≫ (P ⊗ K).toCycles (n - 1) n := by
    apply (cancel_mono ((P ⊗ K).iCycles n)).mp
    dsimp only [z]
    rw [Category.assoc, cycles_i, whiskerRight_comp_tensorHom_assoc, toCycles_i,
      Category.assoc, toCycles_i, Category.assoc,
      CochainComplex.ιTensorObj_d _ _ _ _ _ _ _ (by omega), Preadditive.comp_add,
      Linear.comp_units_smul, ← whiskerLeft_comp_assoc, iCycles_d]
    simp [tensorHom_def']
  rw [← Category.assoc, e, Category.assoc, toCycles_comp_homologyπ, comp_zero]

private theorem boundary_right (b : ℤ) (hb : b + 1 = j) :
    P.cycles i ◁ K.toCycles b j ≫ cycles P K i j n h ≫ (P ⊗ K).homologyπ n = 0 := by
  subst j
  let z := i.negOnePow • ((P.iCycles i ▷ K.X b) ≫ ιTensorObj P K i b (n - 1) (by omega))
  have e : P.cycles i ◁ K.toCycles b (b + 1) ≫ cycles P K i (b + 1) n h =
      z ≫ (P ⊗ K).toCycles (n - 1) n := by
    apply (cancel_mono ((P ⊗ K).iCycles n)).mp
    dsimp only [z]
    rw [Category.assoc, cycles_i, whiskerLeft_comp_tensorHom_assoc, toCycles_i,
      Category.assoc, toCycles_i, Linear.units_smul_comp, Category.assoc,
      CochainComplex.ιTensorObj_d _ _ _ _ _ _ _ (by omega), Preadditive.comp_add,
      Linear.comp_units_smul, ← comp_whiskerRight_assoc, iCycles_d,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_add, smul_smul,
      Int.units_mul_self, one_smul, tensorHom_def, Category.assoc]
  rw [← Category.assoc, e, Category.assoc, toCycles_comp_homologyπ, comp_zero]

private theorem exists_product :
    ∃ d : P.homology i ⊗ K.homology j ⟶ (P ⊗ K).homology n,
      (P.homologyπ i ⊗ₘ K.homologyπ j) ≫ d =
        cycles P K i j n h ≫ (P ⊗ K).homologyπ n := by
  let l := CokernelCofork.isColimitMapBifunctor
    (P.homologyIsCokernel (i - 1) i (by simp))
    (K.homologyIsCokernel (j - 1) j (by simp)) (curriedTensor C)
  obtain ⟨d, hd⟩ := CokernelCofork.IsColimit.desc' l
    (cycles P K i j n h ≫ (P ⊗ K).homologyπ n) (by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, comp_zero]
        exact boundary_left P K i j n h (i - 1) (by omega)
      · rw [coprod.inr_desc_assoc, comp_zero]
        exact boundary_right P K i j n h (j - 1) (by omega))
  refine ⟨d, ?_⟩
  rw [tensorHom_def]
  exact hd

/-- Cross product on the ordinary cohomology of a tensor model. -/
def product : P.homology i ⊗ K.homology j ⟶ (P ⊗ K).homology n :=
  (exists_product P K i j n h).choose

@[reassoc]
theorem product_π : (P.homologyπ i ⊗ₘ K.homologyπ j) ≫ product P K i j n h =
    cycles P K i j n h ≫ (P ⊗ K).homologyπ n :=
  (exists_product P K i j n h).choose_spec

omit [IsGrothendieckAbelian.{v} C] [MonoidalPreadditive C] in
/-- The product is determined by its values on cocycles. -/
theorem ext {D : C} {a b : P.homology i ⊗ K.homology j ⟶ D}
    (e : (P.homologyπ i ⊗ₘ K.homologyπ j) ≫ a =
      (P.homologyπ i ⊗ₘ K.homologyπ j) ≫ b) : a = b := by
  have : Epi (P.homologyπ i ▷ K.cycles j) := (tensorRight _).map_epi _
  have : Epi (P.homology i ◁ K.homologyπ j) := (tensorLeft _).map_epi _
  rw [tensorHom_def, Category.assoc, Category.assoc] at e
  exact (cancel_epi (P.homology i ◁ K.homologyπ j)).mp
    ((cancel_epi (P.homologyπ i ▷ K.cycles j)).mp e)

variable {P K} {P' K' : CochainComplex C ℤ}

@[reassoc]
private theorem cycles_naturality (f : P ⟶ P') (g : K ⟶ K') :
    (cyclesMap f i ⊗ₘ cyclesMap g j) ≫ cycles P' K' i j n h =
      cycles P K i j n h ≫ cyclesMap (f ⊗ₘ g) n := by
  apply (cancel_mono ((P' ⊗ K').iCycles n)).mp
  rw [Category.assoc, cycles_i, tensorHom_comp_tensorHom_assoc, cyclesMap_i,
    cyclesMap_i, Category.assoc, cyclesMap_i, cycles_i_assoc, tensorHom_def f g,
    comp_f, CochainComplex.Monoidal.ι_whiskerRight_assoc,
    CochainComplex.ιTensorObj_whiskerLeft_f, tensorHom_comp_whiskerRight_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- The cohomology cross product commutes with maps of both complexes. -/
@[reassoc]
theorem product_naturality (f : P ⟶ P') (g : K ⟶ K') :
    (homologyMap f i ⊗ₘ homologyMap g j) ≫ product P' K' i j n h =
      product P K i j n h ≫ homologyMap (f ⊗ₘ g) n := by
  apply ext P K i j
  rw [tensorHom_comp_tensorHom_assoc, homologyπ_naturality, homologyπ_naturality,
    ← tensorHom_comp_tensorHom, Category.assoc, product_π, cycles_naturality_assoc,
    product_π_assoc, homologyπ_naturality]

end Langlands.Ngo.Nonstandard.CapCycles
