import Langlands.Stabilization.Geometric.UnipotentWeakApproximation
import Langlands.Global.GlobalCompletionWeakApproximation
import Langlands.GroupScheme.Unipotent.PerfectFieldSplitProof
import Langlands.GroupScheme.Unipotent.SplitAffineSpaceProof
import Langlands.GroupScheme.AffinePointFiniteCoordinates

/-! # Weak approximation by affine coordinates on a unipotent group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.Global
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

/-- Project mixed scalar approximation to precisely the places in the given set. -/
theorem AtPlace.denseRange_diagonal (F : Type u) [Field F] [NumberField F]
    (V : Finset (Place F)) :
    DenseRange (fun (x : F) (v : V) => algebraMap F (AtPlace F v.val) x) := by
  classical
  let S : Finset (FinitePlace F) := V.preimage Sum.inr Sum.inr_injective.injOn
  let π : ((∀ w : InfinitePlace F, InfiniteCompletion F w) ×
      (∀ v : S, FiniteCompletion F v.val)) → ∀ v : V, AtPlace F v.val :=
    fun z v => match v with
    | ⟨.inl w, _⟩ => z.1 w
    | ⟨.inr w, hw⟩ => z.2 ⟨w, Finset.mem_preimage.mpr hw⟩
  have hc : Continuous π := by
    apply continuous_pi
    rintro ⟨w | w, hw⟩
    · exact (continuous_apply w).comp continuous_fst
    · exact (continuous_apply (⟨w, Finset.mem_preimage.mpr hw⟩ : ↥S)).comp continuous_snd
  have hs : Function.Surjective π := by
    intro y
    refine ⟨⟨fun w => if h : Sum.inl w ∈ V then y ⟨.inl w, h⟩ else 0,
      fun v => y ⟨.inr v.val, Finset.mem_preimage.mp v.property⟩⟩, ?_⟩
    funext v
    rcases v with ⟨w | w, hw⟩
    · exact dite_eq_left hw
    · rfl
  have hd := hs.denseRange.comp (denseRange_numberFieldFiniteCompletionDiagonal F S) hc
  refine hd.mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨x, ?_⟩
  funext v
  rcases v with ⟨w | w, _⟩ <;> rfl

/-- Weak approximation at mixed places via the underlying affine space of a
smooth connected unipotent group. -/
theorem unipotentWeakApproximation : UnipotentWeakApproximationStatement.{u} := by
  intro F _ _ V U _ _ hconn hu
  let (v : ↥V) : TopologicalSpace (U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) :=
    U.affinePointsTopologicalSpace (CommAlgCat.of F (AtPlace F v.val))
  let : IsAffineHom U.X.hom := isAffineHom_of_isAffine _
  obtain ⟨n, hn⟩ := perfectFieldUnipotentSplit F U hconn hu
  obtain ⟨e⟩ := splitUnipotentAffineSpaceStatement F n U inferInstance hn
  let J := ULift.{u} (Fin n)
  let R := CommRingCat.of F
  let Y := ringTest F (MvPolynomial J F)
  let isoSpec : Over.mk (𝔸(J; Spec R) ↘ Spec R) ≅ Y :=
    Over.isoMk (AffineSpace.SpecIso J R) (by
      change (AffineSpace.SpecIso J R).hom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) = _
      rw [← AffineSpace.SpecIso_inv_over, Iso.hom_inv_id_assoc]
      rfl)
  let E : AffineCoordinateRing F U.X ≃ₐ[F] MvPolynomial J F :=
    (affineCoordinateAlgEquiv F (e ≪≫ isoSpec)).symm.trans (spectrumCoordinateAlgEquiv F _)
  let P (v : ↥V) : U.affinePoints (CommAlgCat.of F (AtPlace F v.val)) ≃ₜ (J → AtPlace F v.val) :=
    (U.affinePointsAlgebraHomeomorph (CommAlgCat.of F (AtPlace F v.val))).trans
      ((AlgPoint.congr E).trans (AlgPoint.polynomialPointHomeomorph J))
  have hP (v : ↥V) (s : U.affinePoints (CommAlgCat.of F (AtPlace F v.val))) (i : J) :
      P v s i = U.affinePointEvaluation (CommAlgCat.of F (AtPlace F v.val)) s
        (E.symm (MvPolynomial.X i)) := by
    change (U.affinePointsAlgebraHomeomorph (CommAlgCat.of F (AtPlace F v.val)) s) _ = _
    exact U.affinePointsAlgebraHomeomorph_apply _ s _
  let T : (J → ∀ v : V, AtPlace F v.val) → (∀ v : V, J → AtPlace F v.val) :=
    fun z v i => z i v
  have hc : Continuous T := continuous_pi fun v => continuous_pi fun i =>
    (continuous_apply v).comp (continuous_apply i)
  have hs : Function.Surjective T := fun y => ⟨fun i v => y v i, rfl⟩
  have hd : DenseRange (fun (z : J → F) i (v : V) => algebraMap F (AtPlace F v.val) (z i)) :=
    DenseRange.piMap (fun _ : J => AtPlace.denseRange_diagonal F V)
  let H := Homeomorph.piCongrRight P
  have hden := H.symm.surjective.denseRange.comp (hs.denseRange.comp hd hc) H.symm.continuous
  refine hden.mono ?_
  rintro _ ⟨z, rfl⟩
  let φ : AffineCoordinateRing F U.X →ₐ[F] F := (MvPolynomial.aeval z).comp E.toAlgHom
  let r : U.affinePoints (CommAlgCat.of F F) :=
    (affineSchemePointEquiv F U.X F).symm (AlgPoint.ofAlgHom φ)
  refine ⟨(GaloisPointComparison.rationalCoeffEquiv F U).symm r, H.injective ?_⟩
  rw [Function.comp_apply, H.apply_symm_apply]
  funext v i
  change P v (GaloisPoint.extend F (AtPlace F v.val) U _) i = algebraMap F (AtPlace F v.val) (z i)
  rw [hP, MulEquiv.apply_symm_apply]
  let a := E.symm (MvPolynomial.X i)
  have hr : U.affinePointEvaluation (CommAlgCat.of F F) r a = z i := by
    rw [← U.affineSchemePointEquiv_evaluation (CommAlgCat.of F F),
      show affineSchemePointEquiv F U.X F r = AlgPoint.ofAlgHom φ from Equiv.apply_symm_apply _ _]
    change MvPolynomial.aeval z (E (E.symm (MvPolynomial.X i))) = z i
    rw [E.apply_symm_apply, MvPolynomial.aeval_X]
  exact (U.affinePointEvaluation_map (CommAlgCat.ofHom (Algebra.ofId F (AtPlace F v.val))) r a).trans
    (congrArg (algebraMap F (AtPlace F v.val)) hr)

end Langlands.Stabilization.Geometric
