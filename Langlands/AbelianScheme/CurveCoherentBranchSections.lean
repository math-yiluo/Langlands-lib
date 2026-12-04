import Langlands.AbelianScheme.CurveAffineBranchResidues
import Langlands.AbelianScheme.CurveNormalizationCoherentSequence
import Langlands.AlgebraicGeometry.Modules.OpenCohomologyVanishing

/-! # Affine sections of the coherent normalization quotient -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.Modules.DerivedSections

noncomputable section

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k))
  (ν : Y ⟶ X) [IsAffineHom ν] {U : X.Opens} (hU : IsAffineOpen U)

/-- The quotient of normalization functions on the affine chart by functions from its base. -/
abbrev affineNormalizationQuotient : Type u :=
  letI := openSectionAlgebra p U
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  Γ(Y, ν ⁻¹ᵁ U) ⧸ (affineAppAlgHom p ν hU).toLinearMap.range

/-- On an affine open the sections of the coherent normalization quotient are the quotient
of the normalization functions by the base functions. -/
theorem nonempty_affineNormalizationQuotient_linearEquiv_sections
    [IsSchemeTheoreticallyDominant ν] :
    letI := openSectionAlgebra p U
    letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
    Nonempty (affineNormalizationQuotient p ν hU ≃ₗ[k]
      (relativeGlobalSections (U.ι ≫ p)).obj ((coherentNormalizationQuotient ν).restrict U.ι)) := by
  letI := openSectionAlgebra p U
  letI := openSectionAlgebra (ν ≫ p) (ν ⁻¹ᵁ U)
  let f := affineAppAlgHom p ν hU
  let F := relativeGlobalSections (U.ι ≫ p)
  let R := Scheme.Modules.restrictFunctor U.ι
  let C : ShortComplex X.Modules := coherentNormalizationComplex ν
  let S : ShortComplex U.toScheme.Modules := C.map R
  haveI : IsAffine U.toScheme := hU
  haveI : PreservesFiniteColimits R :=
    inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι))
  have hS : S.ShortExact := (coherentNormalizationComplex_shortExact ν).map_of_exact R
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  haveI : O.IsQuasicoherent := SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
  haveI : S.X₁.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor U.ι O
  obtain ⟨e⟩ := nonempty_sectionsQuotientLinearEquiv_of_isAffine (U.ι ≫ p) S hS
  let W := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
  let res := Y.presheaf.mapIso (eqToIso (congrArg (ν ⁻¹ᵁ ·) U.ι_image_top.symm)).op
  have hcomp : ν.app W ≫ res.hom = U.topIso.hom ≫ ν.app U := by
    have h := (ν.naturality (eqToHom U.ι_image_top.symm).op).symm
    change ν.app W ≫ Y.presheaf.map ((TopologicalSpace.Opens.map ν.base).map
      (eqToHom U.ι_image_top.symm)).op =
        X.presheaf.map (eqToHom U.ι_image_top.symm).op ≫ ν.app U at h
    rw [eqToHom_map] at h
    exact h
  let e₂ : F.obj S.X₂ ≃ₗ[k] Γ(Y, ν ⁻¹ᵁ U) :=
    { toAddEquiv := res.commRingCatIsoToRingEquiv.toAddEquiv
      map_smul' c x := by
        let b : Γ(Y, ν ⁻¹ᵁ W) := x
        let s : Γ(U, ⊤) := (structureRingHom (U.ι ≫ p)).hom c
        change res.hom (ν.app W ((U.ι.appIso ⊤).inv s) * b) =
          algebraMap k Γ(Y, ν ⁻¹ᵁ U) c * res.hom b
        rw [Scheme.Opens.ι_appIso]
        change res.hom (ν.app W s * b) = algebraMap k Γ(Y, ν ⁻¹ᵁ U) c * res.hom b
        rw [map_mul]
        congr 1
        exact (congrArg (fun h : Γ(X, W) ⟶ Γ(Y, ν ⁻¹ᵁ U) ↦ h s) hcomp).trans (f.commutes c) }
  have hr : (LinearMap.range (F.map S.f).hom).map e₂.toLinearMap = f.toLinearMap.range := by
    rw [← LinearMap.range_comp]
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨U.topIso.hom a, ?_⟩
      exact (congrArg (fun h : Γ(X, W) ⟶ Γ(Y, ν ⁻¹ᵁ U) ↦ h a) hcomp).symm
    · rintro ⟨a, rfl⟩
      refine ⟨U.topIso.inv a, ?_⟩
      change res.hom (ν.app W (U.topIso.inv a)) = ν.app U a
      have h := congrArg (fun f : Γ(X, W) ⟶ Γ(Y, ν ⁻¹ᵁ U) ↦ f (U.topIso.inv a)) hcomp
      change res.hom (ν.app W (U.topIso.inv a)) = ν.app U (U.topIso.hom (U.topIso.inv a)) at h
      exact h.trans (congrArg (ν.app U) (Iso.inv_hom_id_apply U.topIso a))
  exact ⟨(Submodule.Quotient.equiv _ _ e₂ hr).symm.trans e⟩

end Langlands.AbelianScheme
