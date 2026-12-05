import Langlands.Shimura.PEL.HarrisComplexLieDeterminant
import Langlands.AbelianScheme.ComplexRationalFullFaithfulness
import Langlands.AlgebraicGeometry.Modules.PullbackAffineSections
import Langlands.Shimura.PEL.HarrisTaylorCMComplexModuliPoints

/-! # Complex Lie coordinates of a rational action -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.AbelianScheme Langlands.Scheme.Modules

variable {F A : Type} [Field F] [Algebra ℚ F] [Ring A] [Algebra ℚ A]
  (p : ComplexBase ⟶ Spec (.of F)) (u : ComplexExponentialSystem)
  (X : AbelianScheme ComplexBase)

/-- The global Lie sections over the complex point, with scalars acting
through the affine global-sections isomorphism, are the complex Lie space of
the exponential system: the identity map is complex linear. -/
def fieldLieComplexLieEquiv : FieldLie ℂ X ≃ₗ[ℂ] ComplexLie X where
  toFun v := (v : Γ(X.Lie, ⊤))
  invFun v := (v : Γ(X.Lie, ⊤))
  map_add' _ _ := rfl
  map_smul' c v := (moduleSpecΓFunctor_smul (X.Lie) c (v : Γ(X.Lie, ⊤))).symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- In the chosen complex coordinates, the coordinate differential of a
rational endomorphism is its rational Lie map on global sections. -/
theorem coordinates_rationalCoordinateDifferential (r : Hom0 X X)
    (v : Fin (u.obj X).dimension → ℂ) :
    ((u.obj X).coordinates (u.rationalCoordinateDifferential r v) : Γ(X.Lie, ⊤)) =
      (lieMap0 p r).app ⊤ ((u.obj X).coordinates v : Γ(X.Lie, ⊤)) := by
  induction r using TensorProduct.inductionOn with
  | add r s hr hs =>
    rw [map_add, LinearMap.add_apply, map_add, lieMap0_add, hr, hs]
    rfl
  | tmul q f =>
    let := rationalLinearOverBase p
    rw [u.rationalCoordinateDifferential_tmul, LinearMap.smul_apply,
      ← Rat.cast_smul_eq_qsmul ℂ q, map_smul, lieMap0_tmul]
    have hc : (u.obj X).coordinates (u.coordinateDifferential f v) =
        (complexLieFunctor.map f).hom ((u.obj X).coordinates v) := by
      simp only [ComplexExponentialSystem.coordinateDifferential, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [hc]
    have hs := moduleSpecΓFunctor_smul X.Lie (q : ℂ)
      ((complexLieFunctor.map f).hom ((u.obj X).coordinates v))
    have hq : (Scheme.ΓSpecIso (.of ℂ)).inv.hom (q : ℂ) =
        restrictScalar ⊤ (((scalarsFromBase p).comp (algebraMap ℚ F)) q) :=
      congrArg (fun φ : ℚ →+* Γ(ComplexBase, ⊤) => φ q)
        (RingHom.ext_rat ((Scheme.ΓSpecIso (.of ℂ)).inv.hom.comp (Rat.castHom ℂ))
          ((restrictScalar ⊤).comp ((scalarsFromBase p).comp (algebraMap ℚ F))))
    change _ = restrictScalar ⊤ (((scalarsFromBase p).comp (algebraMap ℚ F)) q) •
      (lieMap f).app ⊤ ((u.obj X).coordinates v : Γ(X.Lie, ⊤))
    rw [← hq]
    exact hs

/-- The complex Lie action of a rational action on global sections has the
characteristic polynomials of the coordinate differentials. -/
theorem complexFieldLieAction_charpoly (i : A →ₐ[ℚ] End0 X) (a : A) :
    (complexFieldLieAction p X i a).charpoly =
      (u.rationalCoordinateDifferential (i a).asHom).charpoly := by
  let e : (Fin (u.obj X).dimension → ℂ) ≃ₗ[ℂ] FieldLie ℂ X :=
    (u.obj X).coordinates.trans (fieldLieComplexLieEquiv X).symm
  have he : complexFieldLieAction p X i a =
      e.conj (u.rationalCoordinateDifferential (i a).asHom) := by
    apply LinearMap.ext
    intro w
    rw [LinearEquiv.conj_apply_apply]
    have h := coordinates_rationalCoordinateDifferential p u X (i a).asHom (e.symm w)
    have hw : ((u.obj X).coordinates (e.symm w) : Γ(X.Lie, ⊤)) = (w : Γ(X.Lie, ⊤)) := by
      change (fieldLieComplexLieEquiv X).symm ((u.obj X).coordinates
        ((u.obj X).coordinates.symm (fieldLieComplexLieEquiv X w))) = w
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hw] at h
    exact h.symm
  rw [he, LinearEquiv.charpoly_conj]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.AbelianScheme Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))

/-- At the complex test point of the geometric tower, the normalized reflex
determinant condition on a rational action says exactly that the coordinate
differentials have the complex-conjugated Kottwitz characteristic
polynomials. -/
theorem harrisRationalLieDeterminantCondition_complex_iff (u : ComplexExponentialSystem)
    (X : AbelianScheme ComplexBase) (i : A →ₐ[ℚ] End0 X) :
    D.HarrisRationalLieDeterminantCondition C hΦ (D.harrisTaylorReflexStructure C β) X i ↔
      ∀ a : A, (u.rationalCoordinateDifferential (i a).asHom).charpoly =
        (D.kottwitzHodgeCharpoly C a).map Complex.conjAe.toRingHom := by
  rw [← D.harrisTaylorCMFullAlgebraLieDeterminantCondition_iff_reflex C β X i,
    cmHarrisComplexEmbedding_comp D C]
  refine (D.harrisTaylorCMFullAlgebraLieDeterminantCondition_complex_charpoly_iff C X i).trans ?_
  exact forall_congr' fun a => by
    rw [complexFieldLieAction_charpoly _ u X i a]

end Langlands.Shimura.CentralSimpleUnitaryData
