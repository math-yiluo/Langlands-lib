import Langlands.Ngo.Nonstandard.GenericGalois
import WeilConjectures.SixFunctors.ProEtale.Adic.ForgetCoherence

/-! # Monodromy on sections at the generic point of a support -/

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

attribute [local instance 30000] Geometry.Perverse.adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}

section Field
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ U)
    (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ t = t)

/-- Pullback along a field map over the base, in coordinates given by
sections of the pulled back module. -/
def fieldPull (N : Modules ℓ U) (v : (fieldFiber Ω ℓ).obj ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N)) :
    (fieldFiber Ω ℓ).obj ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N) :=
  fieldSectionValue ℓ Ω _ (upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) a h N
    ((fieldSectionValue ℓ Ω _).symm v))

private lemma pullSection_comp {S T : Scheme.{u}} (f : S ⟶ T) {b : T ⟶ U} {c : S ⟶ U}
    (e : f ≫ b = c) {N N' : Modules ℓ U} (p : N ⟶ N')
    (v : 𝟙_ (Modules ℓ T) ⟶ (b)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N) :
    upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) f e N v ≫
      (c)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map p =
    upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) f e N'
      (v ≫ (b)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map p) := by
  subst c
  simp only [upperStarSectionMap, eqToHom_refl, Category.comp_id, Category.assoc,
    Functor.map_comp]
  rw [← (CondensedRing.upperStarComp (Profinite.padicAlgClRingObj ℓ) f b).inv.naturality p]
  rfl

lemma fieldPull_naturality {N N' : Modules ℓ U} (p : N ⟶ N')
    (v : (fieldFiber Ω ℓ).obj ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj N)) :
    (fieldFiber Ω ℓ).map ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map p) (fieldPull t a h N v) =
    fieldPull t a h N' ((fieldFiber Ω ℓ).map ((t)^*⟦Profinite.padicAlgClRingObj ℓ⟧.map p) v) := by
  obtain ⟨v, rfl⟩ := (fieldSectionValue ℓ Ω _).surjective v
  rw [← fieldSectionValue_comp, fieldPull, fieldPull, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, ← fieldSectionValue_comp, pullSection_comp]

lemma adicFieldEquiv_pull (A : AdicSheaf ℓ U) (z : (adicEval t ℓ).obj A) :
    adicFieldEquiv t A ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections a t h A) z) =
    fieldPull t a h ((adicSheafEquivCondensedMod ℓ U).functor.obj A) (adicFieldEquiv t A z) := by
  obtain ⟨v, rfl⟩ := (bijective_stalkElement A t).surjective z
  rw [adicFieldEquiv_galois, adicFieldEquiv_apply, fieldPull, AddEquiv.symm_apply_apply]

def fieldPullAt {G : Modules ℓ U ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (e : G ≅ (t)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fieldFiber Ω ℓ)
    (N : Modules ℓ U) (z : G.obj N) : G.obj N :=
  e.inv.app N (fieldPull t a h N (e.hom.app N z))

end Field

section Restriction

-- Use the choices of instances made for lisse transport.
attribute [-instance] ModuleCat.instIsRightAdjointForgetLinearMapIdCarrier
  ModuleCat.isGrothendieckAbelian_of_commRing
  CategoryTheory.hasGlobalSectionsFunctor_of_hasLimitsOfShape

private lemma restriction_eq {S : Scheme.{u}} (t : S ⟶ U) (a : S ⟶ S) (h : a ≫ t = t)
    (A : AdicSheaf ℓ U) :
    (resOver (WeilCoefficients.{u} ℓ) a h).app A.X = galoisGlobalSections a t h A := by
  refine (resOver_app a h A.X).trans (congrArg
    (fun p => (globalSectionsToUpperStar (WeilCoefficients.{u} ℓ) a).app
      ((t)^*[WeilCoefficients.{u} ℓ].obj A.X) ≫ (Sheaf.Γ _ _).map p) ?_)
  exact (upperStarFactor_inv_app a h A.X).trans (by
    rw [Mod.comp_hom', adicUpperStarComp_inv_app_hom, adicUpperStarCongr_hom_app_hom])

open Scheme.FiniteEtale in
lemma monodromy_globalSections {K : Type u} [Field K] (t : Spec (.of K) ⟶ U)
    (M : LisseMonodromy ℓ U K) (A : LisseSheaf ℓ U)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (z : StalkSpace (pointOfAlgebra (AlgebraicClosure K) t) A) :
    M.rep _ A (galoisToAut t σ) z = (WeilCoefficients.toModuleCat ℓ).map
      (galoisGlobalSections (specMapIso σ.toRingEquiv).hom _
        (specMapIso_hom_comp_pointOfAlgebra t σ) A.obj) z := by
  exact congrArg (fun f => (WeilCoefficients.toModuleCat ℓ).map f z)
    ((Henniart.Laumon.LisseMonodromy.mono_galoisToAut_hom_app M t σ A).trans
      (restriction_eq _ _ _ A.obj))

end Restriction

section Coverage
open Scheme.FiniteEtale
variable {Γ : Type w} [Group Γ] {V : Type (u+1)} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]

/-- On a regular irreducible open, a comparison for each field automorphism
suffices to cover all monodromy operators. -/
theorem CoversMonodromy.of_genericGalois [IsLocallyNoetherian U] [IsRegular U]
    [IrreducibleSpace U] (b : U) (hb : IsGenericPoint b Set.univ)
    (M : LisseMonodromy ℓ U (U.residueField b)) (A : LisseSheaf ℓ U)
    (ψ : Representation (PadicAlgCl ℓ) Γ V) (e : StalkSpace (geometricPoint U b) A ≃ₗ[PadicAlgCl ℓ] V)
    (h : ∀ σ, ∃ γ : Γ, ∀ z, e (M.rep _ A (genericGaloisPath b σ) z) = ψ γ (e z)) :
    CoversMonodromy M (geometricPoint U b) A ψ e := by
  intro g
  obtain ⟨σ, rfl⟩ := genericGaloisPath_surjective b hb g
  exact h σ

end Coverage
end Langlands.Ngo.Nonstandard
