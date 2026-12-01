import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGroups
import Langlands.Geometry.Building.KPUnramifiedApartmentLift
import Langlands.Geometry.Building.KPLocalMoyPrasadProductWith
import Langlands.Geometry.Building.UnramifiedApartmentGaloisStability
import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.TorusFiltration.FunctorialityProof
import Langlands.Geometry.Building.RootFunctionGaloisAction
import Langlands.Geometry.Building.GaloisTranslationAction
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Torus.BaseChange

/-!
# Galois invariance of the minimal congruent Moy–Prasad groups of a lift

Let `L` be a special-torus apartment lift of building data `P` of `G` over `F`, and
`K = F^ur`. Every lifted point `e y` is fixed by `Aut(K/F)`, and the special torus `T` is
defined over `F`. This module proves that coefficient conjugation by every `σ ∈ Aut(K/F)`
preserves `G(K)ᵐᶜ_{e y, r}` (KP Remark 13.2.3 for the minimal congruent torus term):

* `σ(U_{a, e y, r}) = U_{σ a, e y, r}`, because `e y` is fixed, so `σ` permutes the root
  factors of the sharp part;
* the centralizer `C` of `T_K` in `G_K` is the scalar extension of the centralizer `C'` of `T`
  over `F`, so `C'` is an `F`-torus, and the minimal congruent filtration of `C'_K` is
  stable under `Aut(K/F)`; functoriality of that filtration along `C ≅ C'_K` transports
  the stability to the torus part.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance galoisInvarianceAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

private theorem galoisInvarianceMapComp {k : Type u} [Field k]
    {G H M : GroupScheme (Spec (CommRingCat.of k))}
    (f : G ⟶ H) (g : H ⟶ M) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
    (L : t.ApartmentLift)

/-- Coefficient conjugation by `σ` carries `U_{a, e y, r}` into `U_{σ a, e y, r}`: the
lifted point `e y` is fixed by `σ`. -/
theorem rationalConjugate_mem_filtration
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) (y : P.Apartment)
    (a : characterLattice L.buildingData.S) (r : ℝ)
    (g : rationalPoints (baseChanged F (UnramifiedClosure F) G))
    (hg : g ∈ L.buildingData.filtration (L.e y) a r) :
    rationalConjugate F (UnramifiedClosure F) G σ g ∈
      L.buildingData.filtration (L.e y)
        (characterLattice.galoisRepresentation F (UnramifiedClosure F) t.T σ a) r := by
  have h := (rationalConjugate_mem_rootFiltration_iff F (UnramifiedClosure F) t.iT σ
    (L.e y).val a r g).mpr hg
  rw [L.fixed y σ] at h
  exact h

/-- Coefficient conjugation preserves the root part `G(K)^♯_{e y, r}`. -/
theorem map_rationalConjugate_sharpFiltration_le
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) (y : P.Apartment) (r : ℝ) :
    (L.buildingData.apartment.sharpFiltration (L.e y) (fun _ => r)).map
        (rationalConjugate F (UnramifiedClosure F) G σ).toMonoidHom ≤
      L.buildingData.apartment.sharpFiltration (L.e y) (fun _ => r) := by
  rw [KPApartmentData.sharpFiltration_eq_iSup, Subgroup.map_iSup]
  refine iSup_le fun a => ?_
  rintro _ ⟨g, hg, rfl⟩
  have hmem := L.rationalConjugate_mem_filtration σ y a.1 r g hg
  exact le_iSup (fun b : relativeRoots L.buildingData.i =>
    L.buildingData.apartment.filtration (L.e y) b.1 r)
    (galoisRootAction F (UnramifiedClosure F) t.iT σ a) hmem

/-- Coefficient conjugation preserves the torus part `j(C(K)ᵐᶜ_r)`, where `C = Z_{G_K}(T_K)`. -/
theorem map_rationalConjugate_minimalCongruentTorusImage_le
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) (r : ℝ≥0) :
    (L.buildingData.torusImageWith
        (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r).map
        (rationalConjugate F (UnramifiedClosure F) G σ).toMonoidHom ≤
      L.buildingData.torusImageWith
        (L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus) r := by
  -- An `F`-model of the centralizer of the special torus.
  have hTK : IsAffineHom t.upstairsTorus.X.hom :=
    t.isMaximalSplitTorus.isSplitSubtorus.1.isAffineHom
  have hT : IsAffineHom t.T.X.hom := by
    obtain ⟨h1, h2, h3⟩ := fieldExtension_fpqc F (inertiaFixedField F)
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := t.T.X.hom) (g := algebraBaseMap F (inertiaFixedField F)) ⟨⟨h1, h2⟩, h3⟩ hTK
  obtain ⟨Z, j, hj, hjc⟩ := fieldCentralizerRepresentability F t.T G hT t.iT
  have hcl : IsClosedSubgroup
      ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map j) :=
    hjc.baseChange _
  have hrep : (torusCentralizer t.upstairsInclusion).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map j) := by
    rw [torusCentralizer_baseChange]
    exact hj.baseChange _
  set jK := (GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).map j with hjK
  let q := L.centralizer.isRepresentedBy.isoOfIsRepresentedBy hrep
  have hq : q.hom ≫ jK = L.centralizer.j :=
    L.centralizer.isRepresentedBy.isoOfIsRepresentedBy_hom_comp hrep
  -- The `F`-model is a torus.
  have hZK : IsTorus ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).obj Z) :=
    IsTorus.of_iso q.symm L.centralizer_isTorus
  have hZ : IsTorus Z := IsTorus.of_baseChange hZK
  let Zc : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := Z, comm := hZ.isCommMonObj }
  have : IsAffine (torusUnramifiedBaseChange F Zc).X.left := by
    have : IsAffine (baseChanged F (UnramifiedClosure F) G).X.left :=
      isAffine_of_isAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom
    have : IsClosedImmersion jK.hom.hom.left := hcl
    exact isAffine_of_isAffineHom jK.hom.hom.left
  have hTk : IsTorus (torusUnramifiedBaseChange F Zc).toGrp := IsTorus.baseChange hZ
  have hstab := minimalCongruentGaloisStable F Zc hZ r
  -- Elementwise comparison.
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hqz : rationalPoints.map q.hom z ∈
      minimalCongruentPoints F (torusUnramifiedBaseChange F Zc) hTk r :=
    minimalCongruentFunctoriality F (L.buildingData.centralizerTorus L.centralizer_isTorus)
      (torusUnramifiedBaseChange F Zc) L.centralizer_isTorus hTk
      (Additive.ofMul q.hom : L.buildingData.centralizerTorus L.centralizer_isTorus ⟶
        torusUnramifiedBaseChange F Zc) r ⟨z, hz, rfl⟩
  have hσ := hstab σ _ hqz
  set w := rationalConjugate F (UnramifiedClosure F) Z σ (rationalPoints.map q.hom z) with hw
  have hwmem : rationalPoints.map q.inv w ∈
      L.buildingData.minimalCongruentTorusFiltration L.centralizer_isTorus r :=
    minimalCongruentFunctoriality F (torusUnramifiedBaseChange F Zc)
      (L.buildingData.centralizerTorus L.centralizer_isTorus) hTk L.centralizer_isTorus
      (Additive.ofMul q.inv : torusUnramifiedBaseChange F Zc ⟶
        L.buildingData.centralizerTorus L.centralizer_isTorus) r ⟨w, hσ, rfl⟩
  refine ⟨rationalPoints.map q.inv w, hwmem, ?_⟩
  have hinv : rationalPoints.map q.hom (rationalPoints.map q.inv w) = w := by
    change (w ≫ q.inv.hom.hom) ≫ q.hom.hom.hom = w
    simp only [Category.assoc, ← Grp.comp_hom_hom, q.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]
  calc rationalPoints.map L.centralizer.j (rationalPoints.map q.inv w)
      = rationalPoints.map jK (rationalPoints.map q.hom (rationalPoints.map q.inv w)) := by
        rw [← hq, galoisInvarianceMapComp]
    _ = rationalPoints.map jK w := by rw [hinv]
    _ = rationalConjugate F (UnramifiedClosure F) G σ
          (rationalPoints.map jK (rationalPoints.map q.hom z)) :=
        (rationalConjugate_naturality F (UnramifiedClosure F) j σ _).symm
    _ = (rationalConjugate F (UnramifiedClosure F) G σ).toMonoidHom
          (rationalPoints.map L.centralizer.j z) := by
        rw [← galoisInvarianceMapComp, hq]
        rfl

/-- Coefficient conjugation by `σ` maps `G(K)ᵐᶜ_{e y, r}` into itself. -/
theorem map_rationalConjugate_minimalCongruentMoyPrasad_le
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) (y : P.Apartment) (r : ℝ≥0) :
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r).map
        (rationalConjugate F (UnramifiedClosure F) G σ).toMonoidHom ≤
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r := by
  rw [MaximalUnramified.BuildingData.minimalCongruentMoyPrasad,
    MaximalUnramified.BuildingData.moyPrasadWith_eq_sup, Subgroup.map_sup]
  exact sup_le_sup (L.map_rationalConjugate_minimalCongruentTorusImage_le σ r)
    (L.map_rationalConjugate_sharpFiltration_le σ y r)

/-- **Galois invariance of `G(K)ᵐᶜ_{e y, r}`** (KP Remark 13.2.3): coefficient conjugation by
every `σ ∈ Aut(K/F)` maps `G(K)ᵐᶜ_{e y, r}` onto itself. -/
theorem map_rationalConjugate_minimalCongruentMoyPrasad
    (σ : UnramifiedClosure F ≃ₐ[F] UnramifiedClosure F) (y : P.Apartment) (r : ℝ≥0) :
    (L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r).map
        (rationalConjugate F (UnramifiedClosure F) G σ).toMonoidHom =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e y) r := by
  refine le_antisymm (L.map_rationalConjugate_minimalCongruentMoyPrasad_le σ y r) ?_
  intro g hg
  refine ⟨rationalConjugate F (UnramifiedClosure F) G σ⁻¹ g,
    L.map_rationalConjugate_minimalCongruentMoyPrasad_le σ⁻¹ y r ⟨g, hg, rfl⟩, ?_⟩
  change rationalConjugate F (UnramifiedClosure F) G σ
    (rationalConjugate F (UnramifiedClosure F) G σ⁻¹ g) = g
  rw [← rationalConjugate_mul, mul_inv_cancel, rationalConjugate_one]

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
