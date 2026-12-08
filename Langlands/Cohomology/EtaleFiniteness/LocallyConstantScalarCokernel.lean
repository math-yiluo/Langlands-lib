import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Geometry.EtaleInverseImageLinear
import Langlands.Geometry.EtaleInverseImageRestriction

/-! # Cokernels of scalar multiplication on locally constant étale coefficients -/

noncomputable section

namespace Langlands.Cohomology

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {X Z : Scheme.{u}}

local notation "Const[" Y "]" => constantSheaf (Scheme.smallEtaleTopology Y) (ModuleCat R)

private theorem constantSheaf_map_smul_id (Y : Scheme.{u}) (r : R) (M : ModuleCat.{u} R) :
    Const[Y].map (r • 𝟙 M) = r • 𝟙 (Const[Y].obj M) := by
  let adj := (constantSheafΓAdj Y.smallEtaleTopology (ModuleCat.{u} R)).ofNatIsoRight
    (sectionsIso Y R)
  let E := (sheafSections Y.smallEtaleTopology (ModuleCat.{u} R)).obj (op (⊤_ Y.Etale))
  apply (adj.homEquiv M (Const[Y].obj M)).injective
  have h := adj.homEquiv_naturality_left (r • 𝟙 M) (𝟙 (Const[Y].obj M))
  calc
    _ = r • adj.unit.app M := by
      simpa only [Category.comp_id, adj.homEquiv_id, Linear.smul_comp, Category.id_comp] using h
    _ = _ := by
      rw [adj.homEquiv_unit]
      change r • adj.unit.app M = adj.unit.app M ≫ E.map (r • 𝟙 (Const[Y].obj M))
      change r • adj.unit.app M = adj.unit.app M ≫ (r • 𝟙 (E.obj (Const[Y].obj M)))
      rw [Linear.comp_smul]
      exact (Category.comp_id (r • adj.unit.app M)).symm

/-- On an étale object trivializing the original module sheaf, the cokernel
of a scalar is constant with value the cokernel of that scalar on the
trivializing module. -/
def restrictionScalarCokernelIso (f : Z ⟶ X) [Etale f] (r : R)
    {F : ModuleSheaf X R} {M : ModuleCat.{u} R}
    (e : (EtalePullback.restriction f (ModuleCat.{u} R)).obj F ≅ Const[Z].obj M) :
    (EtalePullback.restriction f (ModuleCat.{u} R)).obj (cokernel (r • 𝟙 F)) ≅
      Const[Z].obj (cokernel (r • 𝟙 M)) := by
  let T := EtalePullback.restriction f (ModuleCat.{u} R)
  letI : T.IsLeftAdjoint := (restrictionGeometricAdjunction f (ModuleCat.{u} R)).isLeftAdjoint
  have hmap : T.map (r • 𝟙 F) = r • 𝟙 (T.obj F) := by rw [Functor.map_smul, T.map_id]
  exact PreservesCokernel.iso T _ ≪≫ cokernelIsoOfEq hmap ≪≫
    cokernel.mapIso _ (r • 𝟙 (Const[Z].obj M)) e e (by
      simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]) ≪≫
    cokernelIsoOfEq (constantSheaf_map_smul_id Z r M).symm ≪≫
    (PreservesCokernel.iso Const[Z] (r • 𝟙 M)).symm

/-- The cokernel of scalar multiplication on a finite locally constant
étale module sheaf is finite locally constant. -/
theorem IsFiniteLocallyConstantEtaleSheaf.scalarCokernel {F : ModuleSheaf X R}
    (hF : IsFiniteLocallyConstantEtaleSheaf F) (r : R) :
    IsFiniteLocallyConstantEtaleSheaf (cokernel (r • 𝟙 F)) := by
  intro x
  obtain ⟨U, M, hx, hM, ⟨e⟩⟩ := hF x
  have : Etale U.hom := U.prop
  have hfin : Finite (cokernel (r • 𝟙 M) : ModuleCat.{u} R) :=
    Finite.of_surjective _ ((ModuleCat.epi_iff_surjective (cokernel.π (r • 𝟙 M))).mp inferInstance)
  exact ⟨U, cokernel (r • 𝟙 M), hx, hfin, ⟨restrictionScalarCokernelIso U.hom r e⟩⟩

/-- Inverse image reflects a scalar cokernel when it is bijective on maps
into finite locally constant sheaves. In particular, the hypothesis on maps
holds for restriction to the generic fibre of a smooth trait model. -/
theorem isScalarCokernel_of_inverseImage (j : Z ⟶ X)
    (hHom : ∀ {A B : ModuleSheaf X R}, IsFiniteLocallyConstantEtaleSheaf B →
      Function.Bijective ((inverseImage j R).map (X := A) (Y := B)))
    {F G : ModuleSheaf X R} (hF : IsFiniteLocallyConstantEtaleSheaf F)
    (hG : IsFiniteLocallyConstantEtaleSheaf G) (r : R) (g : F ⟶ G)
    (h : (inverseImage j R).map (r • 𝟙 F) ≫ (inverseImage j R).map g = 0)
    (hc : IsColimit (CokernelCofork.ofπ ((inverseImage j R).map g) h)) :
    ∃ (w : (r • 𝟙 F) ≫ g = 0), Nonempty (IsColimit (CokernelCofork.ofπ g w)) := by
  let T := inverseImage j R
  have w : (r • 𝟙 F) ≫ g = 0 := (hHom hG).injective (by rw [Functor.map_comp, Functor.map_zero]; exact h)
  let q := cokernel.desc (r • 𝟙 F) g w
  let e₁ := PreservesCokernel.iso T (r • 𝟙 F)
  let e₂ : cokernel (T.map (r • 𝟙 F)) ≅ T.obj G :=
    (cokernelIsCokernel (T.map (r • 𝟙 F))).coconePointUniqueUpToIso hc
  let e := e₁ ≪≫ e₂
  have he₂ : cokernel.π (T.map (r • 𝟙 F)) ≫ e₂.hom = T.map g :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel (T.map (r • 𝟙 F))) hc
      WalkingParallelPair.one
  have hq : T.map q = e.hom := by
    have : Epi (T.map (cokernel.π (r • 𝟙 F))) := T.map_epi _
    apply (cancel_epi (T.map (cokernel.π (r • 𝟙 F)))).mp
    rw [← T.map_comp]
    change T.map (cokernel.π (r • 𝟙 F) ≫ cokernel.desc (r • 𝟙 F) g w) = _
    rw [cokernel.π_desc]
    exact ((PreservesCokernel.π_iso_hom_assoc T (r • 𝟙 F) e₂.hom).trans he₂).symm
  have hQ := hF.scalarCokernel r
  obtain ⟨k, hk⟩ := (hHom hQ).surjective e.inv
  change T.map k = e.inv at hk
  let e' : cokernel (r • 𝟙 F) ≅ G :=
    { hom := q
      inv := k
      hom_inv_id := (hHom hQ).injective (by rw [Functor.map_comp, hq, hk, Iso.hom_inv_id, T.map_id])
      inv_hom_id := (hHom hG).injective (by rw [Functor.map_comp, hk, hq, Iso.inv_hom_id, T.map_id]) }
  exact ⟨w, ⟨IsColimit.ofIsoColimit (cokernelIsCokernel _) (Cofork.ext e' (cokernel.π_desc _ _ _))⟩⟩

end Langlands.Cohomology
