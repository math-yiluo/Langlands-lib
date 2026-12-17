import Langlands.AlgebraicGeometry.BundlePatch
import Langlands.AlgebraicGeometry.BundlePatch.Rings
import Langlands.AlgebraicGeometry.Modules.PullbackAffineSections
import Langlands.AlgebraicGeometry.Modules.FiniteProjectiveAffineLocalBases
import Langlands.AlgebraicGeometry.Modules.FiniteLocalBasisDescent
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Module

/-! # Affine section tests for vector bundles -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Function
open AlgebraicGeometry.Scheme.Modules Langlands.Scheme.Modules

namespace Langlands.AlgebraicGeometry.BundlePatch
open Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S T : Scheme.{u}} {M N : S.Modules}

lemma quasicoherent (h : finiteLocallyFree S M) : M.IsQuasicoherent := by
  have := isFinitePresentation_of_hasFiniteLocalBasis M h
  infer_instance

lemma finite_projective_sections (h : finiteLocallyFree S M) {V : S.Opens} (hV : IsAffineOpen V) :
    Module.Finite Γ(S, V) Γ(M, V) ∧ Module.Projective Γ(S, V) Γ(M, V) := by
  let R := Γ(S, V)
  let F := (pullback hV.fromSpec).obj M
  have := quasicoherent h
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} F := by
    constructor
    exact (Langlands.Scheme.Modules.pullbackFiniteLocalBasisRank _ _ hV.fromSpec M).1 h
  have hf := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso (asIso F.fromTildeΓ).symm
  have hm := (tilde_isFiniteLocallyFree_iff R (moduleSpecΓFunctor.obj F)).mp
    ((Scheme.Modules.isFiniteLocallyFree_iff _).mpr hf)
  obtain ⟨hfp, hflat⟩ := (Module.isFiniteLocallyFree_iff R (moduleSpecΓFunctor.obj F)).mp hm
  have : Module.Projective R (moduleSpecΓFunctor.obj F) := Module.Flat.projective_of_finitePresentation
  let e : Γ(M, V) ≃ₗ[R] moduleSpecΓFunctor.obj F :=
    LinearEquiv.ofBijective (fromSpecSectionsLinear M hV).hom (fromSpecSectionsLinear_bijective M hV)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- It suffices to test finite projectivity on an affine open cover. -/
lemma locallyFree_of_sections [M.IsQuasicoherent]
    (H : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ IsAffineOpen V ∧
      Module.Finite Γ(S, V) Γ(M, V) ∧ Module.Projective Γ(S, V) Γ(M, V)) :
    finiteLocallyFree S M := by
  suffices h : Scheme.Modules.IsFiniteLocallyFree M from
    ((Scheme.Modules.isFiniteLocallyFree_iff M).mp h).exists_isFiniteLocallyFreeData
  intro x
  obtain ⟨U, hxU, hU, hf, hp⟩ := H x
  let P := M.restrict hU.fromSpec
  let e : moduleSpecΓFunctor.obj P ≃ₗ[Γ(S, U)] Γ(M, U) :=
    (FieldGlobalFunctions.affineChartSectionsIso M hU).toLinearEquiv
  have : Module.Finite Γ(S, U) (moduleSpecΓFunctor.obj P) := Module.Finite.equiv e.symm
  have : Module.Projective Γ(S, U) (moduleSpecΓFunctor.obj P) := Module.Projective.of_equiv e.symm
  let t : Spec Γ(S, U) := hU.isoSpec.hom ⟨x, hxU⟩
  have ht : hU.fromSpec t = x := by
    change (hU.isoSpec.hom ≫ hU.isoSpec.inv ≫ U.ι) ⟨x, hxU⟩ = x
    simp
  obtain ⟨n, W, htW, ⟨eW⟩⟩ := DerivedSections.exists_freeNeighborhood_of_finite_projective P t
  let j := W.ι ≫ hU.fromSpec
  let E : M.restrict j ≅ SheafOfModules.free
      (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin n)) :=
    (Scheme.Modules.restrictFunctorComp W.ι hU.fromSpec).app M ≪≫ eW
  exact ⟨j.opensRange, ⟨⟨t, htW⟩, ht⟩, _, inferInstanceAs (Finite (ULift.{u} (Fin n))),
    ⟨DerivedSections.freeChartOnOpensRange M j _ E⟩⟩

private lemma iso_of_spec_sections {R : CommRingCat.{u}} {P Q : (Spec R).Modules}
    [P.IsQuasicoherent] [Q.IsQuasicoherent] (a : P ⟶ Q)
    (ha : Bijective (moduleSpecΓFunctor.map a)) : IsIso a := by
  have : IsIso (moduleSpecΓFunctor.map a) := (ConcreteCategory.isIso_iff_bijective _).mpr ha
  let α := Scheme.Modules.fromTildeΓNatTrans (R := R)
  have : IsIso (α.app P) := (inferInstance : IsIso P.fromTildeΓ)
  have : IsIso (α.app Q) := (inferInstance : IsIso Q.fromTildeΓ)
  have : IsIso (α.app P ≫ a) := by
    rw [← show (tilde.functor R).map (moduleSpecΓFunctor.map a) ≫ α.app Q = α.app P ≫ a from
      α.naturality a]
    infer_instance
  exact IsIso.of_isIso_comp_left (α.app P) a

lemma iso_of_sections [M.IsQuasicoherent] [N.IsQuasicoherent] (a : M ⟶ N)
    (H : ∀ x : S, ∃ V : S.Opens, x ∈ V ∧ IsAffineOpen V ∧ Bijective (a.app V)) : IsIso a := by
  apply DerivedSections.isIso_of_affineOpenPullbacks
  intro x
  obtain ⟨V, hx, hV, he⟩ := H x
  refine ⟨_, hV.fromSpec, inferInstance, hV.isoSpec.hom ⟨x, hx⟩, ?_, ?_⟩
  · change (hV.isoSpec.hom ≫ hV.isoSpec.inv ≫ V.ι) ⟨x, hx⟩ = x
    simp
  apply iso_of_spec_sections
  apply (Bijective.of_comp_iff _ (fromSpecSectionsLinear_bijective M hV)).mp
  have H' : moduleSpecΓFunctor.map ((pullback hV.fromSpec).map a) ∘ fromSpecSectionsLinear M hV =
      fromSpecSectionsLinear N hV ∘ a.app V :=
    funext (pullback_map_app_sectionPullbackLE hV.fromSpec a hV.fromSpec_preimage_self.ge)
  rw [H']
  exact (fromSpecSectionsLinear_bijective N hV).comp he

lemma extendsLE (f : T ⟶ S) (M : S.Modules) [M.IsQuasicoherent] {V : S.Opens} {W : T.Opens}
    (h : W ≤ f ⁻¹ᵁ V) (hw : IsAffineOpen W) (hv : IsAffineOpen V) :
    Extends (f.appLE V W h) (sectionPullbackLE f M h) := by
  let := (f.appLE V W h).hom.toAlgebra
  exact ⟨LinearEquiv.ofBijective (pullbackTensorMap f M h).hom
    (pullbackTensorMap_bijective f M h hw hv), pullbackTensorMap_one_tmul f M h⟩

lemma extendsApp (f : T ⟶ S) (M : S.Modules) [M.IsQuasicoherent] {V : S.Opens}
    (hw : IsAffineOpen (f ⁻¹ᵁ V)) (hv : IsAffineOpen V) :
    Extends (f.app V) (sectionPullback f M V) := by
  rw [← show sectionPullbackLE f M (le_refl (f ⁻¹ᵁ V)) =
    ⇑(sectionPullback f M V) from funext (sectionPullbackLE_self f M V), Scheme.Hom.app_eq_appLE]
  exact extendsLE f M _ hw hv

end Langlands.AlgebraicGeometry.BundlePatch
