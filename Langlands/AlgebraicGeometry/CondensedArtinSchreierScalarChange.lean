import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierScalars
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierChartAction
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorDescent
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierProjectorFacts
import WeilConjectures.AlgebraicGeometry.CondensedProjectorCoefficientNaturality
import WeilConjectures.CategoryTheory.ConservativeLeftExactFaithful
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficients
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.PushPadicAlgClUnderived

/-!
# Coefficient change of a condensed Artin–Schreier character image

A character projector is idempotent when the degree of the Artin–Schreier cover
is a unit in the coefficient ring. Whenever the coefficient change comparison
for the pushforward of the regular module is invertible, scalar extension
therefore carries the character image to that of the transported character.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory

namespace Langlands.ProEtale

private theorem normalizedCharacterProjector_idempotent
    {C : Type*} [Category C] [Preadditive C] {R G : Type*} [CommRing R] [Linear R C]
    [AddCommGroup G] [Fintype G] [Invertible (Fintype.card G : R)] {P : C}
    (τ : G → (P ⟶ P)) (hτ : ∀ a b, τ a ≫ τ b = τ (a + b)) (χ : AddChar G R) :
    let e := ∑ a : G, (⅟(Fintype.card G : R) * χ (-a)) • τ a
    e ≫ e = e := by
  classical
  let e := ∑ a : G, (⅟(Fintype.card G : R) * χ (-a)) • τ a
  have he (b : G) : e ≫ τ b = χ b • e := by
    simp only [e, Preadditive.sum_comp, Linear.smul_comp, hτ, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun a ↦ ?_
    simp only [Equiv.coe_addRight, neg_add_rev]
    congr 1
    have h : χ b * χ (-b) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [AddChar.map_add_eq_mul]
    linear_combination (-(⅟(Fintype.card G : R) * χ (-a))) * h
  change e ≫ e = e
  conv_lhs => arg 2; change ∑ a : G, (⅟(Fintype.card G : R) * χ (-a)) • τ a
  simp only [Preadditive.comp_sum, Linear.comp_smul, he, smul_smul, mul_assoc,
    ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    mul_invOf_self, one_smul]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (k : Type u) [Field k] [Fintype k]

local notation "A" => AffineSpace PUnit (Spec (CommRingCat.of k))
local notation "π" => AffineSpace.artinSchreierMap PUnit (Spec (CommRingCat.of k)) (Fintype.card k)

private theorem condensedArtinSchreierTranslation_comp (a b : k) :
    (condensedArtinSchreierTranslationAction Λ k a).asHom ≫
        (condensedArtinSchreierTranslationAction Λ k b).asHom =
      (condensedArtinSchreierTranslationAction Λ k (a + b)).asHom := by
  let F := CondensedRing.upperStar Λ π
  let ρ := condensedArtinSchreierChartProjection Λ k
  let _ := condensedArtinSchreierPullback_reflectsIsomorphisms Λ k
  let _ := Functor.faithful_of_preservesEqualizers_of_reflectsIsomorphisms F
  have := condensedArtinSchreierChart_isIso Λ k
  apply F.map_injective
  apply (cancel_mono (Pi.lift (fun j : Fin (Fintype.card k) ↦
    ρ ((Fintype.equivFin k).symm j)))).1
  apply Pi.hom_ext
  intro c
  simp only [Category.assoc, Pi.lift_comp_π]
  rw [Functor.map_comp, Category.assoc, condensedArtinSchreierChart_translation,
    condensedArtinSchreierChart_translation, condensedArtinSchreierChart_translation, add_assoc,
    add_comm b a]

/-- Invertibility of the cover degree makes the character average idempotent. -/
theorem condensedArtinSchreierProjector_idempotent
    [Invertible (Fintype.card k : MonObj.Γ Λ)] (ψ : AddChar k (MonObj.Γ Λ)) :
    (condensedArtinSchreierProjector Λ k ψ).asHom ≫
      (condensedArtinSchreierProjector Λ k ψ).asHom =
      (condensedArtinSchreierProjector Λ k ψ).asHom := by
  let _ := Mod.linearOfRingHom (MonObj.Γ.mapFunctor (upperStarFromPoint A) (R := Λ))
  rw [condensedArtinSchreierProjector_eq_sum]
  simp only [End.sum_asHom, End.smul_asHom]
  exact normalizedCharacterProjector_idempotent
    (fun a ↦ (condensedArtinSchreierTranslationAction Λ k a).asHom)
    (condensedArtinSchreierTranslation_comp Λ k) ψ

private def imageIsoOfSplitIdempotent {C : Type*} [Category C] [Abelian C]
    {X Y : C} (i : Y ⟶ X) (p : X ⟶ Y) (hp : i ≫ p = 𝟙 Y) : Y ≅ image (p ≫ i) := by
  have : Mono i := mono_of_mono_fac hp
  have : IsSplitEpi p := ⟨⟨⟨i, hp⟩⟩⟩
  exact image.isoStrongEpiMono p i rfl

/-- A functor between abelian categories preserves the image of an idempotent. -/
private def functorImageIdempotentIso {C D : Type*} [Category C] [Abelian C]
    [Category D] [Abelian D] (F : C ⥤ D) {X : C} (e : X ⟶ X) (he : e ≫ e = e) :
    F.obj (image e) ≅ image (F.map e) := by
  have h : image.ι e ≫ factorThruImage e = 𝟙 _ := by
    apply (cancel_epi (factorThruImage e)).1
    apply (cancel_mono (image.ι e)).1
    simpa only [Category.assoc, image.fac_assoc, image.fac, Category.comp_id] using he
  have hf : F.map (image.ι e) ≫ F.map (factorThruImage e) = 𝟙 _ := by
    rw [← F.map_comp, h, F.map_id]
  exact imageIsoOfSplitIdempotent _ _ hf ≪≫
    eqToIso (congrArg (fun f : F.obj X ⟶ F.obj X ↦ image f)
      ((F.map_comp _ _).symm.trans (congrArg F.map (image.fac e))))

variable {Λ}

set_option allowUnsafeReducibility true in
attribute [local reducible] condensedArtinSchreierPushforward Mod.extendScalars

set_option maxHeartbeats 600000 in
/-- The condensed character image commutes with coefficient change if pushforward of
the regular module along the Artin–Schreier cover does. -/
def condensedArtinSchreierSheafExtendScalarsIso
    {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (MonObj.Γ Λ))
    [IsIso ((pushHom a π).app (Mod.regular (condensedRingObj Λ A)))] :
    (Mod.extendScalars (coefficientMap a A)).obj (condensedArtinSchreierSheaf Λ k ψ) ≅
      condensedArtinSchreierSheaf Λ' k ((MonObj.Γ.map a).toMonoidHom.compAddChar ψ) := by
  let F := Mod.extendScalars (coefficientMap a A)
  let M := Mod.regular (condensedRingObj Λ A)
  let e := asIso ((pushHom a π).app M) ≪≫
    (CondensedRing.lowerStar Λ' π).mapIso (Mod.extendScalarsObjRegularIso (coefficientMap a A))
  let P := (condensedArtinSchreierProjector Λ k ψ).asHom
  let Q := (condensedArtinSchreierProjector Λ' k
    ((MonObj.Γ.map a).toMonoidHom.compAddChar ψ)).asHom
  have hu : Mod.extendUnitHom (coefficientMap a A) _ ≫ e.hom.hom =
      (ProEtale.lowerStar Ab.{u + 1} π).map (coefficientMap a A) := by
    simp only [e, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Mod.comp_hom']
    rw [extendUnitHom_comp_pushHom_app_hom_assoc π, CondensedRing.lowerStar_map_hom]
    let G := ProEtale.lowerStar Ab.{u + 1} π
    exact (G.map_comp (Mod.extendUnitHom (coefficientMap a A) M)
      (Mod.extendScalarsObjRegularIso (coefficientMap a A)).hom.hom).symm.trans
        (congrArg G.map (Mod.extendUnitHom_extendHom (coefficientMap a A)
          (Mod.regularHomComap (coefficientMap a A))))
  have h : F.map P ≫ e.hom = e.hom ≫ Q := by
    apply Mod.extendScalarsObj_hom_ext'
    change Mod.extendUnitHom (coefficientMap a A) _ ≫ ((F.map P).hom ≫ e.hom.hom) =
      Mod.extendUnitHom (coefficientMap a A) _ ≫ (e.hom.hom ≫ Q.hom)
    rw [Mod.extendUnitHom_naturality_assoc, hu, ← Category.assoc, hu]
    exact condensed_projector_coefficient_naturality a k (isUnit_of_invertible _) ψ
  change F.obj (image P) ≅ image Q
  let ePQ : Arrow.mk (F.map P) ≅ Arrow.mk Q := Arrow.isoMk e e h.symm
  exact functorImageIdempotentIso F P (condensedArtinSchreierProjector_idempotent Λ k ψ) ≪≫
    im.mapIso ePQ

set_option allowUnsafeReducibility true in
attribute [local semireducible] Mod.extendScalars condensedArtinSchreierPushforward

section SheafOf

variable {X Y : Scheme.{u}}

/-- The condensed Artin–Schreier sheaf of a function is locally free. -/
theorem isLocallyFree_condensedArtinSchreierSheafOf
    [X.Over (Spec (.of k))]
    [Invertible (Fintype.card k : MonObj.Γ Λ)] (ψ : AddChar k (MonObj.Γ Λ))
    (b : Γ(X, ⊤)) :
    IsLocallyFree (condensedRingObj Λ X) (condensedArtinSchreierSheafOf Λ k X ψ b) := by
  have h := condensedArtinSchreier_properties_of_projectors Λ k
    (condensedArtinSchreierProjector_evaluation Λ k)
    (fun χ χ' ↦ (condensedArtinSchreierProjector_products Λ k χ χ').1)
    (condensedArtinSchreierProjector_products Λ k ψ ψ).2 X ψ ψ b
  obtain ⟨U, hU⟩ := h.1
  exact ⟨U, fun i ↦ (isFree_mapMod_iff Λ (U.f i) _).2 (hU i)⟩

private def extendScalarsPullbackIsoOfIso
    {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] (f : X ⟶ Y)
    {P : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y)}
    {Q : Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ' Y)}
    (e : (Mod.extendScalars (coefficientMap a Y)).obj P ≅ Q) :
    (Mod.extendScalars (coefficientMap a X)).obj ((CondensedRing.upperStar Λ f).obj P) ≅
      (CondensedRing.upperStar Λ' f).obj Q :=
  (pullIso a f).app P ≪≫ (CondensedRing.upperStar Λ' f).mapIso e

variable [X.Over (Spec (.of k))]

set_option maxHeartbeats 300000 in
/-- Extension of scalars commutes with the condensed Artin–Schreier sheaf of a function. -/
def condensedArtinSchreierSheafOfExtendScalarsIso
    {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a] [Invertible (Fintype.card k : MonObj.Γ Λ)]
    (ψ : AddChar k (MonObj.Γ Λ)) (b : Γ(X, ⊤))
    [IsIso ((pushHom a π).app (Mod.regular (condensedRingObj Λ A)))] :
    (Mod.extendScalars (coefficientMap a X)).obj (condensedArtinSchreierSheafOf Λ k X ψ b) ≅
      condensedArtinSchreierSheafOf Λ' k X ((MonObj.Γ.map a).toMonoidHom.compAddChar ψ) b := by
  let f := AffineSpace.homOfVector (X ↘ Spec (.of k)) (fun _ : PUnit ↦ b)
  exact extendScalarsPullbackIsoOfIso a f (condensedArtinSchreierSheafExtendScalarsIso k a ψ)

end SheafOf

end Langlands.ProEtale
