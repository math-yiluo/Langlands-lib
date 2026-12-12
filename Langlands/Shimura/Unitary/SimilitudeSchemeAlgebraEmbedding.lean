import Langlands.GroupScheme.Reductive.Basic
import Langlands.Shimura.Unitary.SimilitudeSchemeAlgebraMap

/-! # Closed embeddings of affine similitude schemes -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

open GroupScheme

universe u

variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (σ : AlgebraInvolution R A) (τ : AlgebraInvolution R B)
  {κ : Type u} [Fintype κ] {κ' : Type u} [Fintype κ']
  (b : Module.Basis κ R A) (d : Module.Basis κ' R B)
  (f : A →ₐ[R] B) (hf : ∀ a, f (σ a) = τ (f a))
  (r : B →ₗ[R] A) (hr : Function.LeftInverse r f)

include hr in
private theorem baseChange_leftInverse {S : Type u} [CommRing S] [Algebra R S]
    (x : S ⊗[R] A) :
    r.baseChange S (Algebra.TensorProduct.map (AlgHom.id S S) f x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp [hr a]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem retraction_changeCoefficients {S T : Type u} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (c : S →ₐ[R] T) (x : S ⊗[R] B) :
    changeCoefficients c (r.baseChange S x) = r.baseChange T (changeCoefficients c x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The coordinate ring map that evaluates ambient coordinates on the image of the universal
similitude. -/
def coordinateRestriction :
    τ.similitudeCoordinateRing d →ₐ[R] σ.similitudeCoordinateRing b :=
  τ.similitudeHom d
    (mapAlgebra σ τ f hf _ (σ.universalSimilitude b))

include hr in
private theorem coordinateRestriction_surjective :
    Function.Surjective (coordinateRestriction σ τ b d f hf) := by
  let C := σ.similitudeCoordinateRing b
  let D := τ.similitudeCoordinateRing d
  let q : D →ₐ[R] C := coordinateRestriction σ τ b d f hf
  let fC : C ⊗[R] A →ₐ[C] C ⊗[R] B := Algebra.TensorProduct.map (AlgHom.id C C) f
  let x := σ.universalSimilitude b
  let y := mapAlgebra σ τ f hf C x
  have hpoint : τ.similitudePoint d q = y := τ.similitudePoint_similitudeHom d y
  have hu : Units.map (changeCoefficients q).toMonoidHom (τ.universalUnit d) =
      Units.map fC.toMonoidHom (σ.universalUnit b) :=
    congrArg (fun z => z.val.1) hpoint
  have huv : Units.map (changeCoefficients q).toMonoidHom (τ.universalUnit d)⁻¹ =
      Units.map fC.toMonoidHom (σ.universalUnit b)⁻¹ := by
    simpa only [map_inv] using congrArg Inv.inv hu
  have hcoord (a : (C ⊗[R] A)ˣ) (z : (D ⊗[R] B)ˣ)
      (hz : Units.map (changeCoefficients q).toMonoidHom z = Units.map fC.toMonoidHom a)
      (i : κ) : coordinate b a.val i ∈ q.range := by
    refine ⟨coordinate b (r.baseChange D (z : D ⊗[R] B)) i, ?_⟩
    have hz' : changeCoefficients q (z : D ⊗[R] B) = fC (a : C ⊗[R] A) :=
      congrArg Units.val hz
    change q (coordinate b (r.baseChange D (z : D ⊗[R] B)) i) = coordinate b a.val i
    rw [← coordinate_changeCoefficients b q _ i, retraction_changeCoefficients, hz']
    exact congrArg (fun v : C ⊗[R] A => coordinate b v i)
      (baseChange_leftInverse f r hr (a.val : C ⊗[R] A))
  have hgen (j : SimilitudeVariable κ) :
      σ.similitudeQuotient b (X j) = σ.similitudeValues b x j := by
    have h := σ.similitudeHom_quotient b (σ.universalSimilitude b) (X j)
    rw [σ.similitudeHom_universalSimilitude b, AlgHom.id_apply, aeval_X] at h
    exact h
  have hvar (j : SimilitudeVariable κ) : σ.similitudeQuotient b (X j) ∈ q.range := by
    rw [hgen]
    cases j with
    | unit i => exact hcoord (σ.universalUnit b) (τ.universalUnit d) hu i
    | unitInv i => exact hcoord (σ.universalUnit b)⁻¹ (τ.universalUnit d)⁻¹ huv i
    | multiplier =>
      refine ⟨τ.similitudeQuotient d (X .multiplier), ?_⟩
      change τ.similitudeHom d y (τ.similitudeQuotient d (X .multiplier)) =
        σ.similitudeValues b x .multiplier
      rw [similitudeHom_quotient, aeval_X]
      rfl
    | multiplierInv =>
      refine ⟨τ.similitudeQuotient d (X .multiplierInv), ?_⟩
      change τ.similitudeHom d y (τ.similitudeQuotient d (X .multiplierInv)) =
        σ.similitudeValues b x .multiplierInv
      rw [similitudeHom_quotient, aeval_X]
      rfl
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R (σ.similitudeIdeal b) a
  change σ.similitudeQuotient b p ∈ q.range
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [← algebraMap_eq, AlgHom.commutes]
      exact q.range.algebraMap_mem a
  | add p p' hp hp' =>
      rw [map_add]
      exact q.range.add_mem hp hp'
  | mul_X p j hp =>
      rw [_root_.map_mul]
      exact q.range.mul_mem hp (hvar j)

include hr in
/-- A compatible algebra inclusion with a linear retraction gives a closed subgroup. -/
theorem isClosedSubgroup_mapHom :
    IsClosedSubgroup (mapHom σ τ b d f hf) := by
  change IsClosedImmersion (mapHom σ τ b d f hf).hom.hom.left
  rw [mapHom, Corepresented.groupSchemeMap_hom]
  apply IsClosedImmersion.spec_of_surjective
  change Function.Surjective (τ.similitudeHom d
    (mapAlgebra σ τ f hf _ (σ.similitudePoint b (AlgHom.id R _))))
  rw [σ.similitudePoint_id]
  exact coordinateRestriction_surjective σ τ b d f hf r hr

end Langlands.Shimura.AlgebraInvolution.SchemeModel
