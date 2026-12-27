import Langlands.Ngo.Nonstandard.CapCycles
import WeilConjectures.Algebra.Homology.Monoidal.MapHomologicalComplex
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryHomologyNatIso
import WeilConjectures.Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! # Transport of cohomology pairings along exact monoidal functors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

universe u v u' v'
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex Functor.LaxMonoidal

namespace Langlands.Ngo.Nonstandard.CapCycles

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (P K : CochainComplex C ℤ) (i j n : ℤ) (h : i + j = n)

local notation "CF" => F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The comparison on cycles, oriented from cycles after applying the functor. -/
def compareCycles : ((CF).obj P).cycles i ≅ F.obj (P.cycles i) :=
  (P.sc i).mapCyclesIso F

@[reassoc]
theorem compareCycles_i : (compareCycles F P i).hom ≫ F.map (P.iCycles i) =
    ((CF).obj P).iCycles i := (P.sc i).mapCyclesIso_hom_iCycles F

@[reassoc]
theorem compareCycles_π : ((CF).obj P).homologyπ i ≫
    (F.mapHomologicalComplexHomologyIso (.up ℤ) i).hom.app P =
    (compareCycles F P i).hom ≫ F.map (P.homologyπ i) := by
  rw [Functor.mapHomologicalComplexHomologyIso_hom_app_eq]
  exact (P.sc i).homologyπ_comp_mapHomologyIso_hom F

variable [IsGrothendieckAbelian.{v} C] [IsGrothendieckAbelian.{v'} D]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
    [F.Monoidal] [∀ k, PreservesColimitsOfShape
      (Discrete (ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) ⁻¹' {k})) F]

@[reassoc]
theorem map_cycles : cycles ((CF).obj P) ((CF).obj K) i j n h ≫
    cyclesMap (F.mapCochainComplexμIso P K).hom n ≫ (compareCycles F (P ⊗ K) n).hom =
    ((compareCycles F P i).hom ⊗ₘ (compareCycles F K j).hom) ≫
      μ F (P.cycles i) (K.cycles j) ≫ F.map (cycles P K i j n h) := by
  have : Mono (F.map ((P ⊗ K).iCycles n)) :=
    ShortComplex.mono_map_iCycles ((P ⊗ K).sc n) F
  apply (cancel_mono (F.map ((P ⊗ K).iCycles n))).mp
  simp only [Category.assoc, compareCycles_i, cyclesMap_i, cycles_i_assoc,
    Functor.ιTensorObj_mapCochainComplexμIso_hom_f]
  rw [← F.map_comp, cycles_i, F.map_comp, ← μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, compareCycles_i, compareCycles_i]

/-- Applying `F` to the cohomology product agrees with the product of the
mapped complexes under the tensor comparison and the homology comparisons. -/
@[reassoc]
theorem map_product : product ((CF).obj P) ((CF).obj K) i j n h ≫
    homologyMap (F.mapCochainComplexμIso P K).hom n ≫
      (F.mapHomologicalComplexHomologyIso (.up ℤ) n).hom.app (P ⊗ K) =
    ((F.mapHomologicalComplexHomologyIso (.up ℤ) i).hom.app P ⊗ₘ
      (F.mapHomologicalComplexHomologyIso (.up ℤ) j).hom.app K) ≫
      μ F (P.homology i) (K.homology j) ≫ F.map (product P K i j n h) := by
  apply ext ((CF).obj P) ((CF).obj K) i j
  rw [product_π_assoc, homologyπ_naturality_assoc, compareCycles_π, map_cycles_assoc,
    ← F.map_comp, ← product_π, F.map_comp, tensorHom_comp_tensorHom_assoc,
    compareCycles_π, compareCycles_π, ← tensorHom_comp_tensorHom, Category.assoc,
    μ_natural_assoc]

end Langlands.Ngo.Nonstandard.CapCycles
