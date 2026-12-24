import Langlands.Ngo.Nonstandard.GenericMonodromy
import Langlands.AlgebraicGeometry.CondensedQbarGalois

/-! # Pullback of sections and the residue Galois action on perverse stalks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u w
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open LisseMonodromy
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting Geometry.LambdaAdicWeilSheaf
open Langlands.AlgebraicGeometry

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}

section Field
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ U)

private def fieldComparison (ℓ : ℕ) [Fact ℓ.Prime] :
    (adicSheafEquivCondensedMod ℓ U).inverse ⋙ adicEval t ℓ ≅
    (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ :=
  let E := adicSheafEquivCondensedMod ℓ U
  let G := (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ
  Functor.isoWhiskerLeft E.inverse (adicFieldIso t ℓ) ≪≫
    (Functor.associator E.inverse E.functor G).symm ≪≫
    Functor.isoWhiskerRight E.counitIso G ≪≫ Functor.leftUnitor G

private def sectionOperator (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ t = t)
    (A : AdicSheaf ℓ U) (z : (adicEval t ℓ).obj A) : (adicEval t ℓ).obj A :=
  (WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections a t h A) z

private lemma fieldComparison_pull (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ t = t)
    {G : Modules ℓ U ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (e : G ≅ (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ)
    (H : (adicSheafEquivCondensedMod ℓ U).inverse ⋙ adicEval t ℓ ≅ G)
    (he : H ≪≫ e = fieldComparison t ℓ) (N : Modules ℓ U)
    (z : (adicEval t ℓ).obj ((adicSheafEquivCondensedMod ℓ U).inverse.obj N)) :
    H.hom.app N (sectionOperator t a h ((adicSheafEquivCondensedMod ℓ U).inverse.obj N) z) =
    fieldPullAt t a h e N (H.hom.app N z) := by
  let E := adicSheafEquivCondensedMod ℓ U
  let F := (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ
  have cmp (v : (adicEval t ℓ).obj (E.inverse.obj N)) :
      H.hom.app N v = e.inv.app N (F.map (E.counitIso.hom.app N)
        (adicFieldEquiv t (E.inverse.obj N) v)) := by
    have eq : H = fieldComparison t ℓ ≪≫ e.symm := by rw [← he]; simp
    exact congrArg (fun j => j.hom.app N v) eq
  have hv : e.hom.app N (H.hom.app N z) =
      F.map (E.counitIso.hom.app N) (adicFieldEquiv t (E.inverse.obj N) z) :=
    congrArg (fun j => j.hom.app N z) he
  rw [fieldPullAt, hv, cmp]
  exact congrArg (fun x => e.inv.app N x) <|
    (congrArg (fun x => F.map (E.counitIso.hom.app N) x)
      (adicFieldEquiv_pull t a h (E.inverse.obj N) z)).trans
      (fieldPull_naturality t a h (E.counitIso.hom.app N) _)

end Field

section Geometric
attribute [-instance] ModuleCat.instIsRightAdjointForgetLinearMapIdCarrier
  ModuleCat.isGrothendieckAbelian_of_commRing
  CategoryTheory.hasGlobalSectionsFunctor_of_hasLimitsOfShape

unseal CondensedQbarGeometricEvaluation.fiber

open Scheme.FiniteEtale

private lemma specMap_over {K : Type u} [Field K] (t : Spec (.of K) ⟶ U)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (specMapIso σ.toRingEquiv).hom ≫ pointOfAlgebra (AlgebraicClosure K) t =
      pointOfAlgebra (AlgebraicClosure K) t := specMapIso_hom_comp_pointOfAlgebra t σ

variable (b : U)

lemma genericSpecMap_over (σ : ResidueGalois U b) :
    (specMapIso σ.toRingEquiv).hom ≫ geometricPoint U b = geometricPoint U b :=
  specMap_over (K := U.residueField b) (U.fromSpecResidueField b) σ

private def fiberAsPull (ℓ : ℕ) [Fact ℓ.Prime] :
    CondensedQbarGeometricEvaluation.fiber ℓ U b ≅
    (geometricPoint U b)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
      fieldFiber (AlgebraicClosure (U.residueField b)) ℓ := Iso.refl _

/-- The residue field automorphism acts by pullback on the geometric fibre. -/
def residuePull (σ : ResidueGalois U b) (N : Modules ℓ U) :
    (CondensedQbarGeometricEvaluation.fiber ℓ U b).obj N →
      (CondensedQbarGeometricEvaluation.fiber ℓ U b).obj N :=
  fieldPullAt (geometricPoint U b) _ (genericSpecMap_over b σ) (fiberAsPull b ℓ) N

private lemma adicFiberIso_fieldComparison (ℓ : ℕ) [Fact ℓ.Prime] :
    adicFiberIso ℓ b ≪≫ fiberAsPull b ℓ = fieldComparison (geometricPoint U b) ℓ := by
  exact Iso.trans_refl (adicFiberIso ℓ b)

private lemma adicFiberIso_pull (σ : ResidueGalois U b) (N : Modules ℓ U)
    (z : (adicEval (geometricPoint U b) ℓ).obj ((adicSheafEquivCondensedMod ℓ U).inverse.obj N)) :
    (adicFiberIso ℓ b).hom.app N (sectionOperator (geometricPoint U b) _ (genericSpecMap_over b σ)
      ((adicSheafEquivCondensedMod ℓ U).inverse.obj N) z) =
    residuePull b σ N ((adicFiberIso ℓ b).hom.app N z) := by
  exact fieldComparison_pull (geometricPoint U b) _ (genericSpecMap_over b σ) (fiberAsPull b ℓ)
    (adicFiberIso ℓ b) (adicFiberIso_fieldComparison b ℓ) N z

private lemma sectionOperator_restriction {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ U)
    (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ t = t) (A : AdicSheaf ℓ U)
    (z : (adicEval t ℓ).obj A) :
    (WeilCoefficients.toModuleCat ℓ).map ((resOver (WeilCoefficients.{u} ℓ) a h).app A.X) z =
      sectionOperator t a h A z := by
  refine congrArg (fun f => (WeilCoefficients.toModuleCat ℓ).map f z) ?_
  refine (resOver_app a h A.X).trans (congrArg
    (fun p => (globalSectionsToUpperStar (WeilCoefficients.{u} ℓ) a).app
      ((t)^*[WeilCoefficients.{u} ℓ].obj A.X) ≫ (Sheaf.Γ _ _).map p) ?_)
  exact (upperStarFactor_inv_app a h A.X).trans (by
    rw [Mod.comp_hom', adicUpperStarComp_inv_app_hom, adicUpperStarCongr_hom_app_hom])

set_option maxHeartbeats 75000 in
private lemma monodromy_sectionOperator {K : Type u} [Field K] (t : Spec (.of K) ⟶ U)
    (M : LisseMonodromy ℓ U K) (A : LisseSheaf ℓ U)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (z : StalkSpace (pointOfAlgebra (AlgebraicClosure K) t) A) :
    M.rep _ A (galoisToAut t σ) z = sectionOperator (pointOfAlgebra (AlgebraicClosure K) t) _
      (specMap_over t σ) A.obj z :=
  (congrArg (fun f => (WeilCoefficients.toModuleCat ℓ).map f z)
    (Henniart.Laumon.LisseMonodromy.mono_galoisToAut_hom_app M t σ A)).trans
      (sectionOperator_restriction _ _ (specMap_over t σ) A.obj z)

/-- The adic action on the lisse ordinary sheaf in degree `-d` is pullback
on sections under the generic perverse stalk comparison. -/
theorem genericStalkEquiv_rep (K : Heart ℓ U) (d : ℕ) (hl : LisseCohomology ℓ K.obj)
    (M : LisseMonodromy ℓ U (U.residueField b)) (σ : ResidueGalois U b)
    (z : StalkSpace (geometricPoint U b) (lisseOfPerverse d K hl)) :
    genericStalkEquiv K d hl b (M.rep _ _ (genericGaloisPath b σ) z) =
      residuePull b σ ((ordinary ℓ U (-(d : ℤ))).obj K.obj) (genericStalkEquiv K d hl b z) := by
  exact (congrArg (genericStalkEquiv K d hl b)
    (monodromy_sectionOperator (K := U.residueField b) (U.fromSpecResidueField b) M
      (lisseOfPerverse d K hl) σ z)).trans
        (adicFiberIso_pull b σ ((ordinary ℓ U (-(d : ℤ))).obj K.obj) z)

end Geometric

variable {Γ : Type w} [Group Γ] {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- It suffices to realize the pullback of ordinary fibre vectors for each
residue Galois element. -/
theorem CoversMonodromy.of_residuePull [IsLocallyNoetherian U] [IsRegular U]
    [IrreducibleSpace U] (b : U) (hb : IsGenericPoint b Set.univ)
    (M : LisseMonodromy ℓ U (U.residueField b)) (K : Heart ℓ U)
    (d : ℕ) (hl : LisseCohomology ℓ K.obj) (ψ : Representation (PadicAlgCl ℓ) Γ V)
    (e : (heartStalk ℓ b (-(d : ℤ))).obj K ≃ₗ[PadicAlgCl ℓ] V)
    (h : ∀ σ : ResidueGalois U b, ∃ γ : Γ, ∀ z,
      e (residuePull b σ ((ordinary ℓ U (-(d : ℤ))).obj K.obj) z) = ψ γ (e z)) :
    CoversMonodromy M (geometricPoint U b) (lisseOfPerverse d K hl) ψ
      ((genericStalkEquiv K d hl b).trans e) := by
  apply CoversMonodromy.of_genericGalois b hb
  intro σ
  obtain ⟨γ, hγ⟩ := h σ
  exact ⟨γ, fun z => (congrArg e (genericStalkEquiv_rep b K d hl M σ z)).trans (hγ _)⟩

end Langlands.Ngo.Nonstandard
