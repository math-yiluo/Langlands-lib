import Langlands.Geometry.Analytic.SchemeAnalytificationScalarExtension
import Langlands.Geometry.Analytic.SchemeAnalytificationAlgebraicBaseChange

/-! # Naturality of scalar extension for localized scheme analytification -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analytic.SchemeAnalytification.Localized

open SaturatedAtlasPresentation
open AffinoidAtlasPresentation.GroundFieldExtension (localizedFunctor)

variable (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

section OnMaps

variable {X Y : Scheme} (f : X ⟶ Spec (CommRingCat.of K)) (f' : Y ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType f] [LocallyOfFiniteType f'] [IsSeparated f] [IsSeparated f']

/-- The global scalar-extension comparison commutes with the analytification
 of every morphism of separated schemes over the original field. -/
theorem schemeScalarExtensionIso_naturality (g : X ⟶ Y) (hg : g ≫ f' = f) :
    (localizedFunctor K L).map (map K f f' g hg) ≫ (schemeScalarExtensionIso K L f').hom =
      (schemeScalarExtensionIso K L f).hom ≫
        map L (baseChangedStructure (K := L) f) (baseChangedStructure (K := L) f')
          (mapBaseChanged (L := L) g hg) (mapBaseChanged_over g hg) := by
  let D : AffinePair g → (scalarExtendedModel K L f).AnalyticDomain :=
    fun p => scalarExtendedChart K L f p.source
  have hCover : AtlasTopology.LocallyRefines (Set.range fun p => (D p).carrier) {Set.univ} := by
    apply scalarExtendedChart_cover_of_cover K L f (fun p : AffinePair g => p.source)
    intro x
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (x := g x) (U := ⊤) trivial
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := g ⁻¹ᵁ V) hxV
    exact ⟨⟨⟨U, hU⟩, ⟨V, hV⟩, hUV⟩, hxU⟩
  apply localizedHom_ext_of_domainCover D hCover
  intro p
  apply (cancel_epi (scalarExtendedChartIso K L f p.source).hom).mp
  let E := localizedFunctor K L
  let F := map K f f' g hg
  let fL := baseChangedStructure (K := L) f
  let f'L := baseChangedStructure (K := L) f'
  let gL := mapBaseChanged (L := L) g hg
  let gL_over : gL ≫ f'L = fL := mapBaseChanged_over g hg
  let FL := map L fL f'L gL gL_over
  let α := (schemeScalarExtensionIso K L f).hom
  let β := (schemeScalarExtensionIso K L f').hom
  let i := chartInclusion K f p.source
  let j := chartInclusion K f' p.target
  let iL := chartInclusion L fL (baseChangedChart (K := L) f p.source)
  let jL := chartInclusion L f'L (baseChangedChart (K := L) f' p.target)
  let m := affineMap K f f' g hg p.le_preimage
  let mL := affineMap L fL f'L gL gL_over (U := baseChangedChart (K := L) f p.source)
    (V := baseChangedChart (K := L) f' p.target) (baseChangedChart_subordinate (L := L) g hg p.le_preimage)
  let ei := (chartScalarExtensionIso K L f p.source).hom
  let ej := (chartScalarExtensionIso K L f' p.target).hom
  have hOriginal : i ≫ F = m ≫ j := chartInclusion_map K f f' g hg p.le_preimage
  have hChanged : iL ≫ FL = mL ≫ jL := chartInclusion_map L fL f'L gL gL_over
    (baseChangedChart_subordinate (L := L) g hg p.le_preimage)
  have hi : E.map i ≫ α = ei ≫ iL := schemeScalarExtensionIso_chartInclusion K L f p.source
  have hj : E.map j ≫ β = ej ≫ jL := schemeScalarExtensionIso_chartInclusion K L f' p.target
  have hm : E.map m ≫ ej = ei ≫ mL := chartScalarExtensionIso_affineMap K L f f' g hg p.le_preimage
  have hMap : E.map i ≫ (E.map F ≫ β) = E.map i ≫ (α ≫ FL) := by
    calc
      _ = E.map (i ≫ F) ≫ β := by rw [Functor.map_comp, Category.assoc]
      _ = E.map m ≫ (E.map j ≫ β) := by rw [hOriginal, Functor.map_comp, Category.assoc]
      _ = ei ≫ (mL ≫ jL) := by rw [hj, ← Category.assoc, hm, Category.assoc]
      _ = _ := by rw [← hChanged, ← Category.assoc, ← hi, Category.assoc]
  let e := (scalarExtendedChartIso K L f p.source).hom
  let k := (scalarExtendedModel K L f).localizedDomainInclusion (D p)
  have hk : e ≫ k = E.map i := scalarExtendedChartIso_hom_inclusion K L f p.source
  change e ≫ (k ≫ (E.map F ≫ β)) = e ≫ (k ≫ (α ≫ FL))
  calc
    _ = E.map i ≫ (E.map F ≫ β) := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk)
    _ = E.map i ≫ (α ≫ FL) := hMap
    _ = _ := (congrArg (· ≫ _) hk.symm).trans (Category.assoc _ _ _)

end OnMaps

/-- Natural comparison of localized scalar extension and analytification of
 actual algebraic base change. -/
def scalarExtensionAnalytificationIso :
    localizedAnalytification K ⋙ localizedFunctor K L ≅
      separatedOverBaseChange K L ⋙ localizedAnalytification L :=
  NatIso.ofComponents (fun X => by
    let : LocallyOfFiniteType X.obj.hom := X.property.1
    let : IsSeparated X.obj.hom := X.property.2
    exact schemeScalarExtensionIso K L X.obj.hom) (by
      intro X Y a
      let : LocallyOfFiniteType X.obj.hom := X.property.1
      let : LocallyOfFiniteType Y.obj.hom := Y.property.1
      let : IsSeparated X.obj.hom := X.property.2
      let : IsSeparated Y.obj.hom := Y.property.2
      exact schemeScalarExtensionIso_naturality K L X.obj.hom Y.obj.hom a.hom.left (Over.w a.hom))

end Langlands.Analytic.SchemeAnalytification.Localized
