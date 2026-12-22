import Langlands.Stabilization.Elliptic.DualModel.RootGroups
import Langlands.Stabilization.Elliptic.DualModel.Curves
import Langlands.GroupScheme.SplitExistence.TorusWeights
import Langlands.GroupScheme.Dynamic.GeneralLinearStabilizer
import Langlands.Representation.Plancherel.RationalMatrixNormComparison

/-! # Tangent vectors of polynomial curves and the roots of the dual group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.GroupScheme.FlagCore

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic.DualModelConstruction

section General

variable {G : GroupScheme (Spec (CommRingCat.of ℂ))} {n : Type} [Fintype n] [DecidableEq n]

/-- A polynomial curve whose complex values lie in the image of a closed representation is the
matrix of a point with values in the polynomial ring. -/
theorem polynomial_mem_affineRange (ρ : MatrixRepresentation G n)
    [IsClosedImmersion ρ.hom.hom.left] (g : GL n (Polynomial ℂ))
    (h : ∀ r : ℂ, Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom r) g ∈
      (ρ.affineMatrix (CommAlgCat.of ℂ ℂ)).range) :
    g ∈ (ρ.affineMatrix (CommAlgCat.of ℂ (Polynomial ℂ))).range := by
  rw [MatrixRepresentation.mem_affineMatrix_range_iff_zeroLocus]
  intro f hf
  apply Polynomial.funext
  intro r
  have hr := (MatrixRepresentation.mem_affineMatrix_range_iff_zeroLocus ρ ℂ _).mp (h r) f hf
  rw [GeneralLinear.values_map] at hr
  rw [Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply,
    MvPolynomial.comp_aeval]
  convert hr using 2
  congr 1

/-- A monic representation is injective on affine points. -/
theorem affineMatrix_injective (ρ : MatrixRepresentation G n) [Mono ρ.hom.hom]
    (A : CommAlgCat.{0} (CommRingCat.of ℂ)) : Function.Injective (ρ.affineMatrix A) := by
  intro x y h
  apply MatrixRepresentation.pointMatrix_injective ρ _
  rw [MatrixRepresentation.pointMatrix_eq_affineMatrix,
    MatrixRepresentation.pointMatrix_eq_affineMatrix, h]

end General

theorem snd_aeval_eps (p : Polynomial ℂ) :
    TrivSqZeroExt.snd (Polynomial.aeval (DualNumber.eps : DualNumber ℂ) p) = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, TrivSqZeroExt.snd_add, hp, hq, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    rcases k with _ | _ | k
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · rw [pow_succ, pow_succ, mul_assoc, DualNumber.eps_mul_eps, mul_zero, mul_zero]
      simp

theorem fstHom_comp_aeval_eps :
    (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (Polynomial.aeval (DualNumber.eps : DualNumber ℂ)) =
      Polynomial.aeval (0 : ℂ) := by
  apply Polynomial.algHom_ext
  simp

variable (D : BasedDatum.{0,0,0})

/-- A nonzero weight of the dual torus carried by an injective polynomial additive curve in the
Chevalley matrix group is a root of the dual group, that is, a coroot of the datum. -/
theorem coroot_of_curve (y : D.Y) (hy : y ≠ 0) (u : ℂ → GL (Fin (cdata D).n) ℂ)
    (hu : PolyCurve u) (hinj : Function.Injective u) (hmem : ∀ r, u r ∈ (mat D).range)
    (hconj : ∀ (z : DualTorus D) r, (cdata D).torusHom z * u r * ((cdata D).torusHom z)⁻¹ =
      u ((z (Multiplicative.ofAdd y) : ℂ) * r)) :
    y ∈ Set.range D.datum.coroot := by
  have hcl : IsClosedImmersion (embedding D).hom.hom.left := (chev D).closed
  have := (chev D).mono_i
  have hrange : ∀ r : ℂ, Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom r) hu.toGL ∈
      ((embedding D).affineMatrix (CommAlgCat.of ℂ ℂ)).range := by
    intro r
    rw [hu.toGL_map]
    obtain ⟨x, hx⟩ := hmem r
    exact ⟨_, (Plancherel.rationalMatrix_eq_affineMatrix (embedding D) x).symm.trans hx⟩
  obtain ⟨x, hx⟩ := polynomial_mem_affineRange (embedding D) hu.toGL hrange
  let e : Polynomial ℂ →ₐ[ℂ] DualNumber ℂ := Polynomial.aeval DualNumber.eps
  let xε : Lie.AffinePoints (complexDual D) (DualNumber ℂ) :=
    (algSpec (CommRingCat.of ℂ)).map (CommAlgCat.ofHom e).op ≫ x
  have hxε : (embedding D).affineMatrix (CommAlgCat.of ℂ (DualNumber ℂ)) xε =
      Matrix.GeneralLinearGroup.map e.toRingHom hu.toGL := by
    have h := MatrixRepresentation.affineMatrix_naturality (embedding D)
      (S := CommAlgCat.of ℂ (Polynomial ℂ)) (T := CommAlgCat.of ℂ (DualNumber ℂ))
      (CommAlgCat.ofHom e) x
    rw [hx] at h
    exact h
  have hred : (embedding D).affineMatrix (CommAlgCat.of ℂ ℂ)
      (Lie.reduction (complexDual D) xε) = 1 := by
    rw [Lie.reduction, Lie.affineMap_apply]
    rw [MatrixRepresentation.affineMatrix_naturality, hxε]
    apply Units.ext
    ext i k
    change TrivSqZeroExt.fst (e (hu.mat i k)) = ((1 : GL (Fin (cdata D).n) ℂ) :
      Matrix (Fin (cdata D).n) (Fin (cdata D).n) ℂ) i k
    trans (hu.mat i k).eval 0
    · have := congrArg (fun f => f (hu.mat i k)) fstHom_comp_aeval_eps
      simp only [AlgHom.comp_apply] at this
      rw [show TrivSqZeroExt.fst (e (hu.mat i k)) =
        TrivSqZeroExt.fstHom ℂ ℂ ℂ (e (hu.mat i k)) from rfl, this, Polynomial.coe_aeval_eq_eval]
    · rw [hu.mat_eval_apply, hu.zero]
  have hker : xε ∈ lieKernel (complexDual D) ℂ := by
    change Lie.reduction (complexDual D) xε = 1
    exact affineMatrix_injective (embedding D) (CommAlgCat.of ℂ ℂ) (hred.trans (map_one _).symm)
  let ℓ : Additive (lieKernel (chev D).H ℂ) := Additive.ofMul ⟨xε, hker⟩
  have hℓ : (chev D).lieMat ℂ ℓ = hu.velocity := by
    rw [ChevGroup.lieMat_apply]
    change GeneralLinear.DualNumber.coefficients
      ((embedding D).affineMatrix (CommAlgCat.of ℂ (DualNumber ℂ)) xε) = _
    rw [hxε]
    ext i k
    change TrivSqZeroExt.snd (e (hu.mat i k)) = (hu.mat i k).coeff 1
    exact snd_aeval_eps _
  have hℓ0 : ℓ ≠ 0 := by
    intro h0
    apply hu.velocity_ne_zero hinj
    rw [← hℓ, h0, map_zero]
  have hw : (cdata D).IsWeightMatrix y ((chev D).lieMat ℂ ℓ) := by
    rw [hℓ]
    intro c d hcd
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_dualTorus D
    intro z
    have hs := hu.velocity_scale (z (Multiplicative.ofAdd y))
      ((z (Multiplicative.ofAdd ((cdata D).wt c)) : ℂ) *
        (z (Multiplicative.ofAdd (-(cdata D).wt d)) : ℂ)) c d (fun r => by
        have h1 := congrArg (fun g : GL (Fin (cdata D).n) ℂ => (g : Matrix _ _ ℂ) c d) (hconj z r)
        simp only [Units.val_mul] at h1
        rw [ChevGroup.torusHom_conj_apply (D := cdata D)] at h1
        rw [← h1]
        exact mul_right_comm _ _ _)
    have heq := mul_right_cancel₀ hcd hs
    apply Units.ext
    rw [sub_eq_add_neg, sub_eq_add_neg, ofAdd_add, ofAdd_add, map_mul, map_mul, Units.val_mul,
      Units.val_mul, heq, ofAdd_neg, map_inv, Units.val_one, Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ (z (Multiplicative.ofAdd y)).ne_zero
  have : IsAffine (complexDual D).X.left := isAffine_of_isAffineHom (complexDual D).X.hom
  have := (chev D).smooth
  obtain ⟨j, hj⟩ := (chev D).exists_root_of_isWeightMatrix ℓ hℓ0 hy hw
  exact ⟨j, hj⟩

end Langlands.Stabilization.Elliptic.DualModelConstruction
