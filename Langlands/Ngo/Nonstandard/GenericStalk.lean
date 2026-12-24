import Langlands.Ngo.Nonstandard.FieldSections
import Langlands.Ngo.Nonstandard.GenericIntertwiners
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace
import WeilConjectures.SixFunctors.ProEtale.Adic.TwistedSection

/-! # Comparing the adic generic stalk with the perverse fibre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open LisseMonodromy
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Geometry.LambdaAdicWeilSheaf

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}

section Field
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ U) (A : AdicSheaf ℓ U)

abbrev adicEval (ℓ : ℕ) [Fact ℓ.Prime] :=
  AdicSheaf.forget U ⋙ stalkFunctor ℓ t ⋙ WeilCoefficients.toModuleCat ℓ

abbrev condensedEval (ℓ : ℕ) [Fact ℓ.Prime] :=
  (adicSheafEquivCondensedMod ℓ U).functor ⋙
    (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ

private def sectionValue (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (t)^*ᵃ[ℓ].obj A) :
    (condensedEval t ℓ).obj A := fieldSectionValue ℓ Ω _ (condensedSectionOfAdicSection t A v)

private lemma sectionValue_smul (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (t)^*ᵃ[ℓ].obj A)
    (c : PadicAlgCl ℓ) : sectionValue t A (v ≫ AdicSheaf.smul (ULift.up c) _) =
      c • sectionValue t A v := by
  unfold sectionValue
  rw [← AdicSheaf.smul_comp, condensedSectionOfAdicSection_smul_comp,
    scalarEndRingHom_eq_pointUnitEndRingHom, fieldSectionValue_smul]

private lemma compare_values {D : Type*} [AddCommGroup D]
    {V W : ModuleCat.{u+1} (PadicAlgCl ℓ)} (p : D → V) (q : D → W)
    (hp : Function.Bijective p) (hq : Function.Bijective q)
    (ha : ∀ x y, p (x + y) = p x + p y) (hb : ∀ x y, q (x + y) = q x + q y)
    (s : PadicAlgCl ℓ → D → D)
    (hs : ∀ a x, p (s a x) = a • p x) (ht : ∀ a x, q (s a x) = a • q x) :
    ∃ e : V ≃ₗ[PadicAlgCl ℓ] W, ∀ x, e (p x) = q x := by
  let P := AddEquiv.ofBijective (AddMonoidHom.mk' p ha) hp
  let Q := AddEquiv.ofBijective (AddMonoidHom.mk' q hb) hq
  let e := P.symm.trans Q
  have he (x : D) : e (p x) = q x := congrArg Q (P.symm_apply_apply x)
  refine ⟨{ e with map_smul' := ?_ }, he⟩
  intro a z
  obtain ⟨x, rfl⟩ := hp.surjective z
  change e (a • p x) = a • e (p x)
  rw [← hs, he, he, ht]

private lemma exists_adicFieldEquiv :
    ∃ e : (adicEval t ℓ).obj A ≃ₗ[PadicAlgCl ℓ] (condensedEval t ℓ).obj A,
      ∀ v, e (stalkElement (s := t) (G := A) v) = sectionValue t A v := by
  refine compare_values (V := (adicEval t ℓ).obj A) (W := (condensedEval t ℓ).obj A)
    (stalkElement (s := t) (G := A)) (sectionValue t A) (bijective_stalkElement A t)
    ?_ (fun v w => stalkElement_add v w) ?_ (fun c v => v ≫ AdicSheaf.smul (ULift.up c) _)
    (fun c v => stalkElement_comp_smul v c) (fun c v => sectionValue_smul t A v c)
  · exact (fieldSectionValue ℓ Ω _).bijective.comp (bijective_condensedSectionOfAdicSection t A)
  · intro v w
    unfold sectionValue
    rw [condensedSectionOfAdicSection_add]
    exact (fieldSectionValue ℓ Ω _).map_add' _ _

/-- Compare the two field evaluations using the same map out of the unit. -/
def adicFieldEquiv : (adicEval t ℓ).obj A ≃ₗ[PadicAlgCl ℓ] (condensedEval t ℓ).obj A :=
  (exists_adicFieldEquiv t A).choose

lemma adicFieldEquiv_apply (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (t)^*ᵃ[ℓ].obj A) :
    adicFieldEquiv t A (stalkElement v) =
      fieldSectionValue ℓ Ω _ (condensedSectionOfAdicSection t A v) :=
  (exists_adicFieldEquiv t A).choose_spec v

/-- Pullback by a field automorphism over the base is carried to pullback
of the corresponding condensed section by the same automorphism. -/
theorem adicFieldEquiv_galois (σ : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : σ ≫ t = t)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (t)^*ᵃ[ℓ].obj A) :
    adicFieldEquiv t A ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ t h A)
      (stalkElement v)) = fieldSectionValue ℓ Ω _
        (upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ h
          ((adicSheafEquivCondensedMod ℓ U).functor.obj A) (condensedSectionOfAdicSection t A v)) := by
  have hv : (WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ t h A) (stalkElement v) =
      stalkElement (adicUpperStarSectionMap σ t h A v) :=
    galoisGlobalSections_globalSectionOfModHom σ t h A v
  rw [hv, adicFieldEquiv_apply, condensedSectionOfAdicSection_adicUpperStarSectionMap]

/-- Naturality of the comparison for all adic sheaves. -/
def adicFieldIso (ℓ : ℕ) [Fact ℓ.Prime] : adicEval t ℓ ≅ condensedEval t ℓ :=
  NatIso.ofComponents (fun B => (adicFieldEquiv t B).toModuleIso) (fun {B C} f => by
    ext z
    obtain ⟨v, rfl⟩ := (bijective_stalkElement B t).surjective z
    have h : (adicEval t ℓ).map f (stalkElement v) = stalkElement (v ≫ (t)^*ᵃ[ℓ].map f) :=
      (globalSectionOfModHom_comp v ((t)^*ᵃ[ℓ].map f)).symm
    change adicFieldEquiv t C ((adicEval t ℓ).map f (stalkElement v)) =
      (condensedEval t ℓ).map f (adicFieldEquiv t B (stalkElement v))
    rw [h, adicFieldEquiv_apply, adicFieldEquiv_apply]
    rw [← condensedSectionOfAdicSection_comp_map, fieldSectionValue_comp]
    rfl)

end Field

/-- Apply the counit of the equivalence with condensed modules on the base. -/
def adicFiberIso (ℓ : ℕ) [Fact ℓ.Prime] (b : U) :
    (adicSheafEquivCondensedMod ℓ U).inverse ⋙ adicEval (geometricPoint U b) ℓ ≅
    fiber ℓ U b := by
  unfold fiber
  let E := adicSheafEquivCondensedMod ℓ U
  let G := (geometricPoint U b)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
    fieldFiber (AlgebraicClosure (U.residueField b)) ℓ
  exact Functor.isoWhiskerLeft E.inverse (adicFieldIso (geometricPoint U b) ℓ) ≪≫
    (Functor.associator E.inverse E.functor G).symm ≪≫
    Functor.isoWhiskerRight E.counitIso G ≪≫ Functor.leftUnitor G

variable (K : Heart ℓ U) (d : ℕ) (hl : LisseCohomology ℓ K.obj) (b : U)

/-- The lisse sheaf extracted from a perverse object evaluates to the
ordinary stalk in degree minus the dimension. -/
def genericStalkEquiv : StalkSpace (geometricPoint U b) (lisseOfPerverse d K hl) ≃ₗ[PadicAlgCl ℓ]
    (heartStalk ℓ b (-(d : ℤ))).obj K :=
  ((adicFiberIso ℓ b).app ((ordinary ℓ U (-(d : ℤ))).obj K.obj)).toLinearEquiv

/-- The comparison is simultaneous for all perverse endomorphisms. -/
theorem genericStalkComparison :
    IsGenericStalkComparison K d hl b (-(d : ℤ)) (genericStalkEquiv K d hl b) := by
  intro f z
  have h := (adicFiberIso ℓ b).hom.naturality ((ordinary ℓ U (-(d : ℤ))).map f.asHom.hom)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

end Langlands.Ngo.Nonstandard
