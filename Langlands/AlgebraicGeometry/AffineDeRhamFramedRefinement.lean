import Langlands.AlgebraicGeometry.AffineDeRhamTotalRefinement
import Langlands.AlgebraicGeometry.AffineCechDeRhamHodgeFrames
import Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeqRefine

/-! # Refinement in a global frame of relative differentials -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open Langlands.Scheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) {κ : Type u} [Fintype κ] [LinearOrder κ]
  (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ relativeDifferentials f) (n : ℕ)

private abbrev frameSheaf : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) (Set.powersetCard κ n)

private abbrev exteriorBasis (W : X.Opens) (hW : IsAffineOpen W) :=
  (hodgeOneBasis f E W hW).exteriorPower n

private lemma exteriorBasis_restrict {W W' : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (h : W' ≤ W) (i : Set.powersetCard κ n) :
    RelativeForms.mapExterior ((sectionAlgebras f).map (homOfLE h).op).hom n
      (exteriorBasis f E n W hW i) = exteriorBasis f E n W' hW' i := by
  simp only [exteriorBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    RelativeForms.mapExterior_ιMulti]
  apply congrArg (exteriorPower.ιMulti (sectionRing f W') n)
  funext j
  exact hodgeOneBasis_restrict f E hW hW' h _

private abbrev freeBasis (W : X.Opens) :=
  globalSectionBasis (Iso.refl (frameSheaf (X := X) (κ := κ) n)) W

omit [LinearOrder κ] in
private lemma freeBasis_restrict {W W' : X.Opens} (h : W' ≤ W) (i : Set.powersetCard κ n) :
    (frameSheaf (X := X) (κ := κ) n).presheaf.map (homOfLE h).op
      (freeBasis (X := X) (κ := κ) n W i) = freeBasis (X := X) (κ := κ) n W' i := by
  simp only [freeBasis, globalSectionBasis_apply]
  exact (SheafOfModules.sectionsMap (𝟙 (frameSheaf (X := X) (κ := κ) n))
    (SheafOfModules.freeSection i)).property (homOfLE h).op

private def framedSections (W : X.Opens) (hW : IsAffineOpen W) :
    (exteriorForms f n).obj (op W) ≃ₗ[R]
      (OModulePresheaf.ofModules f (frameSheaf (X := X) (κ := κ) n)).obj W := by
  let b := exteriorBasis f E n W hW
  let b' := freeBasis (X := X) (κ := κ) n W
  exact
    { toEquiv := b.equivFun.toEquiv.trans b'.equivFun.symm.toEquiv
      map_add' := fun x y => by
        change b'.equivFun.symm (b.equivFun (x + y)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun r x => by
        let a : sectionRing f W := algebraMap R (sectionRing f W) r
        let y : Langlands.Algebra.ExteriorForms R (sectionRing f W) n := x
        change b'.equivFun.symm (b.equivFun (a • y)) =
          (show Γ(X, W) from a) • b'.equivFun.symm (b.equivFun y)
        rw [map_smul]
        exact b'.equivFun.symm.map_smul (show Γ(X, W) from a) (b.equivFun y) }

private lemma framedSections_restrict {W W' : X.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (h : W' ≤ W) (x : (exteriorForms f n).obj (op W)) :
    framedSections f E n W' hW' (Cech.restrictModule (exteriorForms f n) h x) =
      (OModulePresheaf.ofModules f (frameSheaf (X := X) (κ := κ) n)).res h
        (framedSections f E n W hW x) := by
  let b := exteriorBasis f E n W hW
  let b' := exteriorBasis f E n W' hW'
  let c := freeBasis (X := X) (κ := κ) n W
  let c' := freeBasis (X := X) (κ := κ) n W'
  apply c'.equivFun.injective
  funext i
  let ρ := ((sectionAlgebras f).map (homOfLE h).op).hom
  let M : X.Modules := frameSheaf (κ := κ) n
  let G : Γ(M, W) →ₛₗ[(X.presheaf.map (homOfLE h).op).hom] Γ(M, W') :=
    M.val.restrictₛₗ (homOfLE h).op
  change c'.equivFun (c'.equivFun.symm (b'.equivFun (RelativeForms.mapExterior ρ n x))) i =
    c'.equivFun (G (c.equivFun.symm (b.equivFun x))) i
  rw [c'.equivFun.apply_symm_apply,
    basis_coordinates_map (RelativeForms.mapExterior ρ n) b b'
      (exteriorBasis_restrict f E n hW hW' h),
    basis_coordinates_map G c c' (freeBasis_restrict n h),
    c.equivFun.apply_symm_apply]
  rfl

variable [IsSeparated f] (U : Scheme.AffineOpenCover.{u} X) [Fintype U.I₀]

/-- In a global finite frame, a fixed exterior form row computes the
cohomology of the free sheaf indexed by the increasing wedges. -/
def framedExteriorCechIso :
    (moduleCechComplex U).obj (exteriorForms f n) ≅
      cochainComplex f (coverOpens U) (frameSheaf (X := X) (κ := κ) n) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => (LinearEquiv.piCongrRight fun σ =>
      framedSections f E n _ (isAffineOpen_inter f U σ)).toModuleIso)
    (fun p q hpq => by
      have he : q = p + 1 := hpq.symm
      subst q
      rw [moduleCechComplex_d, cochainComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext τ
      change dCochain f (coverOpens U) (frameSheaf (X := X) (κ := κ) n) p
          (fun σ => framedSections f E n _ (isAffineOpen_inter f U σ) (x σ)) τ =
        framedSections f E n _ (isAffineOpen_inter f U τ) (cechD U (exteriorForms f n) p x τ)
      rw [dCochain_apply, cechD_apply, map_sum]
      simp only [map_zsmul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [framedSections_restrict])

variable (V : Scheme.AffineOpenCover.{u} X) [Fintype V.I₀]
  (β : V.I₀ → U.I₀) (hβ : ∀ i, coverOpens V i ≤ coverOpens U (β i))

private lemma framedExteriorCechIso_natural :
    (moduleCechRefinement U V β hβ).app (exteriorForms f n) ≫ (framedExteriorCechIso f E n V).hom =
      (framedExteriorCechIso f E n U).hom ≫ refineCochain f (coverOpens U) (coverOpens V) β hβ
        (frameSheaf (X := X) (κ := κ) n) := by
  apply HomologicalComplex.hom_ext
  intro p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext σ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, HomologicalComplex.comp_f]
  change framedSections f E n _ (isAffineOpen_inter f V σ)
      (((moduleCechRefinement U V β hβ).app (exteriorForms f n)).f p x σ) =
    (refineCochain f (coverOpens U) (coverOpens V) β hβ (frameSheaf (X := X) (κ := κ) n)).f p
      (fun τ => framedSections f E n _ (isAffineOpen_inter f U τ) (x τ)) σ
  rw [moduleCechRefinement_f_apply, refineCochain_f_apply, framedSections_restrict]
  rfl

include E in
/-- Refinement induces an isomorphism on the cohomology of each exterior
form row over a separated base with a global finite frame. -/
theorem quasiIsoAt_framedExteriorRefinement (p : ℕ) :
    QuasiIsoAt ((moduleCechRefinement U V β hβ).app (exteriorForms f n)) p := by
  let M := frameSheaf (X := X) (κ := κ) n
  let g := refineCochain f (coverOpens U) (coverOpens V) β hβ M
  have key := cohomologyIso_refine f (coverOpens U) (coverOpens V) β hβ M
    U.openCover.iSup_opensRange V.openCover.iSup_opensRange
    (fun i => isAffineOpen_opensRange (U.f i)) (fun i => isAffineOpen_opensRange (V.f i)) p
  let e := cohomologyIso f (coverOpens V) M V.openCover.iSup_opensRange
    (fun i => isAffineOpen_opensRange (V.f i)) p
  have hg : QuasiIsoAt g p := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have he : HomologicalComplex.homologyMap g p ≫ e.hom =
        (cohomologyIso f (coverOpens U) M U.openCover.iSup_opensRange
          (fun i => isAffineOpen_opensRange (U.f i)) p).hom := key
    have : IsIso (HomologicalComplex.homologyMap g p ≫ e.hom) := by
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_right _ e.hom
  rw [← quasiIsoAt_iff_comp_right _ (framedExteriorCechIso f E n V).hom,
    framedExteriorCechIso_natural, quasiIsoAt_iff_comp_left (framedExteriorCechIso f E n U).hom]
  exact hg

end Langlands.AlgebraicGeometry.AffineCechDeRham
