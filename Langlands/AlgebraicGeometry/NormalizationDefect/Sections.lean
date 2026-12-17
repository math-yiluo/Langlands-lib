import Langlands.AlgebraicGeometry.NormalizationDefect.Transport
import Langlands.AlgebraicGeometry.NormalizationQuotient.DirectImage
import Langlands.AlgebraicGeometry.Modules.AffineSectionsBaseChange
import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFreeTFAE
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Module
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Sheaf

/-! # Specialization of sections of the normalization quotient -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.Defect
open Modules.DerivedSections Langlands.Scheme.Modules

variable {Y Z S T : Scheme.{u}} (y : Y ⟶ S) (ξ : Z ⟶ Y)

/-- Identify the transport of the quotient with the adjunct of the
base change isomorphism, by cancelling the quotient projection. -/
lemma transport_adjunction (t : T ⟶ S)
    (e : (Scheme.Modules.pullback (pullback.fst y t)).obj (normalizationQuotient ξ) ≅
      normalizationQuotient (normalizationBaseChange y ξ t))
    (he : (Scheme.Modules.pullback (pullback.fst y t)).map (normalizationQuotientπ ξ) ≫ e.hom =
      structurePushforwardBaseChange y ξ t ≫ normalizationQuotientπ (normalizationBaseChange y ξ t)) :
    (Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst y t)).homEquiv _ _ e.hom =
      normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t) := by
  have : Epi (normalizationQuotientπ ξ) := inferInstanceAs (Epi (cokernel.π (structureToPushforward ξ)))
  apply (cancel_epi (normalizationQuotientπ ξ)).mp
  rw [← Adjunction.homEquiv_naturality_left, he, Adjunction.homEquiv_naturality_right,
    structurePushforwardBaseChange, pushforwardBaseChangeOf_homEquiv, transport_π]
  rfl

lemma iso_transport (hy : IsReducedCurveFamily y) (hξ : IsSimultaneousNormalization y ξ)
    (t : T ⟶ S) :
    IsIso (pushforwardBaseChangeOf y t (pullback.snd y t) (pullback.fst y t) pullback.condition
      (normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t))) := by
  obtain ⟨_, _, hbc⟩ := normalizationQuotientDirectImage S Y Z y ξ hy hξ
  obtain ⟨hi, e, he⟩ := hbc T t
  rw [← transport_adjunction y ξ t e he, Adjunction.homEquiv_unit,
    ← pushforwardBaseChange_comp_pushforward_map]
  infer_instance

variable {R : Type u} [CommRing R] (y : Y ⟶ Spec (.of R))

lemma finite_free [IsLocalRing R] (hy : IsReducedCurveFamily y)
    (hξ : IsSimultaneousNormalization y ξ) :
    Module.Finite R (Sections y ξ) ∧ Module.Free R (Sections y ξ) := by
  obtain ⟨hl, ht, -⟩ := normalizationQuotientDirectImage _ Y Z y ξ hy hξ
  let F := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
  have : F.IsQuasicoherent := inferInstance
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree F :=
    ((Stacks.FiniteLocallyFree.ModuleTFAE.finiteLocallyFree_tfae F).out 3 4).mp (And.intro hl ht)
  have : IsIso F.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ F).mp inferInstance
  have hf := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso (asIso F.fromTildeΓ).symm
  have h := (tilde_isFiniteLocallyFree_iff R (moduleSpecΓFunctor.obj F)).mp
    ((Scheme.Modules.isFiniteLocallyFree_iff _).mpr hf)
  obtain ⟨hfp, hflat⟩ := (Module.isFiniteLocallyFree_iff R (moduleSpecΓFunctor.obj F)).mp h
  change Module.Finite R (moduleSpecΓFunctor.obj F) ∧ Module.Free R (moduleSpecΓFunctor.obj F)
  exact ⟨inferInstance, Module.free_of_flat_of_isLocalRing⟩

/-- Scalar extension of the relative sections is realized by the actual
transport morphism along the base change square. -/
lemma sections_equiv (hy : IsReducedCurveFamily y) (hξ : IsSimultaneousNormalization y ξ)
    (K : Type u) [Field K] (φ : CommRingCat.of R ⟶ CommRingCat.of K) :
    letI := φ.hom.toAlgebra
    let t := Spec.map φ
    ∃ e : K ⊗[R] (Sections y ξ) ≃ₗ[K]
        (Sections (pullback.snd y t) (normalizationBaseChange y ξ t)),
      ∀ x, e (1 ⊗ₜ[R] x) = pull (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t) x := by
  let := φ.hom.toAlgebra
  let t := Spec.map φ
  let F := (Scheme.Modules.pushforward y).obj (normalizationQuotient ξ)
  have := (normalizationQuotientDirectImage _ _ _ y ξ hy hξ).1
  have : F.IsQuasicoherent := inferInstance
  let u := normalizationQuotientTransport _ _ _ _ (fst_comp_eq_normalizationBaseChange_comp_fst y ξ t)
  let a := pushforwardBaseChangeOf y t (pullback.snd y t) (pullback.fst y t) pullback.condition u
  have : IsIso a := iso_transport y ξ hy hξ t
  let E := affineScalarSectionsIso φ F ≪≫ moduleSpecΓFunctor.mapIso (asIso a)
  refine ⟨E.toLinearEquiv, fun x => ?_⟩
  change (moduleSpecΓFunctor.map a) (affineScalarSectionsMap φ F
    ((1 : K) ⊗ₜ[R] x)) = _
  have h := affineScalarSectionsMap_one_tmul φ F x
  refine (congrArg (fun z => moduleSpecΓFunctor.map a z) h).trans ?_
  have hz := pushforwardBaseChangeOf_adjoint_app_top φ y (pullback.snd y t)
    (pullback.fst y t) pullback.condition u x
  rw [Adjunction.homEquiv_unit] at hz
  exact hz

end Langlands.AlgebraicGeometry.Defect
