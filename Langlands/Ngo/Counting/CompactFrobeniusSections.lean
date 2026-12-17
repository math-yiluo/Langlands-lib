import Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace

/-! # Condensed and adic sections at a geometric point -/

noncomputable section

namespace Langlands.Ngo.Counting.FrobeniusComparison

open CategoryTheory MonoidalCategory _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.ProEtale _root_.AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.LambdaAdicWeilSheaf
open scoped CategoryTheory.Obj

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Two additive bijections from the same group of sections give a linear
intertwiner when they respect the same scalar and operator actions. -/
private theorem of_section_bijections {D : Type*} [AddCommGroup D]
    {V W : ModuleCat.{u + 1} (PadicAlgCl ℓ)}
    (p : D → V) (q : D → W) (hp : Function.Bijective p) (hq : Function.Bijective q)
    (padd : ∀ v w, p (v + w) = p v + p w) (qadd : ∀ v w, q (v + w) = q v + q w)
    (s : PadicAlgCl ℓ → D → D)
    (ps : ∀ c v, p (s c v) = c • p v) (qs : ∀ c v, q (s c v) = c • q v)
    (t : D → D) (g : V ⟶ V) (f : W ⟶ W)
    (pg : ∀ v, g (p v) = p (t v)) (qf : ∀ v, f (q v) = q (t v)) :
    ∃ b : V ≃ₗ[PadicAlgCl ℓ] W, ∀ v, b (g v) = f (b v) := by
  let P := AddEquiv.ofBijective (AddMonoidHom.mk' p padd) hp
  let Q := AddEquiv.ofBijective (AddMonoidHom.mk' q qadd) hq
  let e := P.symm.trans Q
  have he (v : D) : e (p v) = q v := congrArg Q (P.symm_apply_apply v)
  let b : V ≃ₗ[PadicAlgCl ℓ] W :=
    { e with
      map_smul' := fun c v ↦ by
        obtain ⟨w, rfl⟩ := hp.surjective v
        change e (c • p w) = c • e (p w)
        rw [← ps, he, he, qs] }
  refine ⟨b, fun v ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hp.surjective v
  change e (g (p w)) = f (e (p w))
  rw [pg, he, he, qf]

section GeometricPoint

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}}

private def asPointVector {N : PointMod ℓ Ω} (v : 𝟙_ (PointMod ℓ Ω) ⟶ N) :
    (pointSections ℓ Ω ⋙ WeilCoefficients.toModuleCat ℓ).obj N := v

omit [IsSepClosed Ω] in
private theorem asPointVector_smul {N : PointMod ℓ Ω} (v : 𝟙_ (PointMod ℓ Ω) ⟶ N)
    (c : PadicAlgCl ℓ) :
    asPointVector ((scalarEndRingHom ℓ (Spec (.of Ω)) c).asHom ≫ v) = c • asPointVector v := by
  rw [scalarEndRingHom_eq_pointUnitEndRingHom]
  rfl

/-- The condensed section induced by an adic section as a vector over `PadicAlgCl ℓ`. -/
private def condensedVector (x : Spec (.of Ω) ⟶ X) (A : AdicSheaf ℓ X)
    (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (x)^*ᵃ[ℓ].obj A) :
    (pointSections ℓ Ω ⋙ WeilCoefficients.toModuleCat ℓ).obj
      ((x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj ((adicSheafEquivCondensedMod ℓ X).functor.obj A)) :=
  asPointVector (condensedSectionOfAdicSection x A v)

private theorem condensedVector_smul (x : Spec (.of Ω) ⟶ X) (A : AdicSheaf ℓ X)
    (c : PadicAlgCl ℓ) (v : AdicSheaf.unit ℓ (Spec (.of Ω)) ⟶ (x)^*ᵃ[ℓ].obj A) :
    condensedVector x A (v ≫ AdicSheaf.smul (ULift.up c) _) = c • condensedVector x A v := by
  rw [← AdicSheaf.smul_comp]
  exact (congrArg asPointVector (condensedSectionOfAdicSection_smul_comp Ω x A c v)).trans
    (asPointVector_smul _ c)

/-- At a separably closed point, an endomorphism acting on condensed sections
by pullback along `σ` induces the adic action `galoisGlobalSections`. -/
theorem condensed_sections_comparison (σ : Spec (.of Ω) ⟶ Spec (.of Ω))
    (x : Spec (.of Ω) ⟶ X) (h : σ ≫ x = x) (A : AdicSheaf ℓ X) :
    let M := (adicSheafEquivCondensedMod ℓ X).functor.obj A
    let N := (x)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M
    let P := pointSections ℓ Ω ⋙ WeilCoefficients.toModuleCat ℓ
    ∀ g : N ⟶ N, (∀ v : 𝟙ₘ ⟶ N, v ≫ g =
        upperStarSectionMap (Profinite.padicAlgClRingObj ℓ) σ h M v) →
      ∃ b : P.obj N ≃ₗ[PadicAlgCl ℓ] ((WeilCoefficients.toModuleCat ℓ).obj
        ((Sheaf.Γ _ _).obj ((x)^*ᵃ[ℓ].obj A).X)),
        ∀ v, b (P.map g v) =
          (WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ x h A) (b v) := by
  intro M N P g hg
  refine of_section_bijections (condensedVector x A) (stalkElement (s := x) (G := A))
    (bijective_condensedSectionOfAdicSection x A) (bijective_stalkElement A x)
    (condensedSectionOfAdicSection_add x A) (fun v w ↦ stalkElement_add v w)
    (fun c v ↦ v ≫ AdicSheaf.smul (ULift.up c) _)
    (condensedVector_smul x A) (fun c v ↦ stalkElement_comp_smul v c)
    (adicUpperStarSectionMap σ x h A) (P.map g)
    ((WeilCoefficients.toModuleCat ℓ).map (galoisGlobalSections σ x h A))
    (fun v ↦ ?_) (fun v ↦ galoisGlobalSections_globalSectionOfModHom σ x h A v)
  exact (hg (condensedSectionOfAdicSection x A v)).trans
    (condensedSectionOfAdicSection_adicUpperStarSectionMap σ x h A v).symm

end GeometricPoint

end Langlands.Ngo.Counting.FrobeniusComparison
