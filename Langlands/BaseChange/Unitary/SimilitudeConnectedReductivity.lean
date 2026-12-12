import Langlands.BaseChange.Unitary.SimilitudeGlobalDatum
import Langlands.GroupScheme.Reductive.AffineWeilConnectedReductive
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.Shimura.Unitary.ComplexGroupPoints
import Langlands.Shimura.Unitary.SchemeScalarExtension

/-! # Connected reductivity from a real similitude chart -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Opposite
open CategoryTheory.MonoidalCategory
open _root_.Algebra
open Langlands.GroupScheme Langlands.Shimura
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.Unitary

section Complex

attribute [local instance 1100] Algebra.toModule

variable {A : Type} [Ring A] [Algebra ℝ A]
  {J : Type} [Fintype J] (b : Module.Basis J ℝ A)
  (s : AlgebraInvolution ℝ A) {n r : ℕ}
  (e : A ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (he : ∀ x, e (s x) = signatureAdjoint n r (e x))

private def complexMatrixPair (C : Type) [CommRing C] [Algebra ℂ C]
    [Algebra ℝ C] [IsScalarTower ℝ ℂ C] :
    C ⊗[ℝ] A ≃ₐ[C] Matrix (Fin n) (Fin n) C × Matrix (Fin n) (Fin n) C :=
  (Algebra.TensorProduct.congr (R := ℝ) (S := C) (AlgEquiv.refl : C ≃ₐ[C] C) e).trans
    (ComplexMatrix.scalarEquiv C n)

include he in
private theorem complexMatrixPair_involution (C : Type) [CommRing C] [Algebra ℂ C]
    [Algebra ℝ C] [IsScalarTower ℝ ℂ C] (x : C ⊗[ℝ] A) :
    complexMatrixPair e C ((s.baseChange C) x) =
      (ComplexMatrix.signatureTransposeInvolution C n r).exchange (complexMatrixPair e C x) := by
  have h : ∀ y : C ⊗[ℝ] A,
      Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) e (s.baseChange C y) =
        (signatureAdjoint n r).baseChange C
          (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) e y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c a =>
      change c ⊗ₜ[ℝ] e (s a) = c ⊗ₜ[ℝ] signatureAdjoint n r (e a)
      rw [he]
    | add x y hx hy => simp only [map_add, hx, hy]
  change ComplexMatrix.scalarEquiv C n
    (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[C] C) e (s.baseChange C x)) = _
  rw [h, ComplexMatrix.scalarEquiv_adjoint]
  rfl

private def complexSimilitudePair (C : Type) [CommRing C] [Algebra ℂ C]
    [Algebra ℝ C] [IsScalarTower ℝ ℂ C] :
    (s.baseChange C).similitudes ≃* (Matrix (Fin n) (Fin n) C)ˣ × Cˣ :=
  (AlgebraInvolution.similitudesEquiv _ _ (complexMatrixPair e C)
    (complexMatrixPair_involution s e he C)).trans
      (ComplexMatrix.signatureTransposeInvolution C n r).exchangeSimilitudesEquiv

private theorem complexSimilitudePair_naturality
    {C C' : Type} [CommRing C] [CommRing C'] [Algebra ℂ C] [Algebra ℂ C']
    [Algebra ℝ C] [Algebra ℝ C'] [IsScalarTower ℝ ℂ C] [IsScalarTower ℝ ℂ C']
    (a : C →ₐ[ℂ] C') (x : (s.baseChange C).similitudes) :
    complexSimilitudePair s e he C'
      (s.baseChangeMap (CommAlgCat.ofHom (a.restrictScalars ℝ)) x) =
      (Units.map a.toRingHom.mapMatrix.toMonoidHom (complexSimilitudePair s e he C x).1,
        Units.map a.toMonoidHom (complexSimilitudePair s e he C x).2) := by
  have h : ∀ y : C ⊗[ℝ] A,
      (complexMatrixPair e C'
        (AlgebraInvolution.changeCoefficients (a.restrictScalars ℝ) y)).1 =
      (complexMatrixPair e C y).1.map a := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c z =>
      ext i j
      simp [complexMatrixPair, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, AlgHom.commutes]
    | add y z hy hz => ext i j; simp [map_add, hy, hz, Matrix.map_apply]
  exact Prod.ext (Units.ext (h x.val.1.val)) (Units.ext rfl)

open AlgebraInvolution (complexTestAlgebra complexTestAlgebraMap complexSimilitudePointsEquiv)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Gℂ" => (GroupScheme.baseChange DeligneTorus.complexBaseMap).obj
  (AlgebraInvolution.SchemeModel.groupScheme b s)
local notation "P" => MonoidalCategory.tensorObj
  (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)) (Gm S).toGrp

private def linearProductPoints (T : Over S) :
    (T ⟶ (P).X) ≃* (Matrix (Fin n) (Fin n) (complexTestAlgebra T))ˣ ×
      (complexTestAlgebra T)ˣ :=
  (productPointsEquiv _ _ T).trans
    ((GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) T).prodCongr (Gm.pointsEquiv S T))

private def splitPoints (T : Over S) : (T ⟶ (Gℂ).X) ≃* (T ⟶ (P).X) :=
  (complexSimilitudePointsEquiv b s T).trans
    ((complexSimilitudePair s e he (complexTestAlgebra T)).trans (linearProductPoints (n := n) T).symm)

private theorem splitPoints_naturality {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ (Gℂ).X) :
    splitPoints b s e he T' (a ≫ x) = a ≫ splitPoints b s e he T x := by
  apply (linearProductPoints (n := n) T').injective
  have h (U : Over S) (y : U ⟶ (Gℂ).X) :
      linearProductPoints U (splitPoints b s e he U y) =
        complexSimilitudePair s e he (complexTestAlgebra U) (complexSimilitudePointsEquiv b s U y) :=
    (linearProductPoints (n := n) U).apply_symm_apply _
  rw [h, AlgebraInvolution.complexSimilitudePointsEquiv_naturality, complexSimilitudePair_naturality]
  have hp (y : T ⟶ (P).X) :
      linearProductPoints T' (a ≫ y) =
        (Units.map (complexTestAlgebraMap a).toRingHom.mapMatrix.toMonoidHom
          (linearProductPoints T y).1,
         Units.map (complexTestAlgebraMap a).toMonoidHom (linearProductPoints T y).2) := by
    simp only [linearProductPoints, MulEquiv.trans_apply, productPointsEquiv_naturality,
      MulEquiv.prodCongr]
    exact Prod.ext (GeneralLinear.pointsEquiv_naturality a _)
      (Gm.pointsEquiv_naturality _ a _)
  rw [hp, h]

include he in
private theorem connectedReductive_complex :
    IsConnectedReductive (Gℂ) := by
  have hP : IsConnectedReductive (P) := DirectProduct.isConnectedReductive_tensor
    (isConnectedReductive_generalLinear ℂ (Fin n)) isSplitTorus_gm.isConnectedReductive
  exact hP.of_iso (GroupScheme.isoOfPoints (splitPoints b s e he)
    (splitPoints_naturality b s e he))

end Complex

section Definite

variable {k M B : Type} [Field k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Ring B] [Algebra M B] [Algebra k B]
  {d n r : ℕ} (b : Module.Basis (Fin d) k B) (s : SecondKindInvolution k M B)

/-- A real signature of the actual involution yields geometric connected reductivity. -/
theorem connectedReductive_similitude_of_signature (a : k →+* ℝ)
    (h : HasSignature s a n r) :
    IsConnectedReductive (globalSimilitudeGroup b s.involution) := by
  let : Algebra k ℝ := a.toAlgebra
  obtain ⟨_, e, he⟩ := h
  let j := DeligneTorus.complexBaseMap
  have hG := connectedReductive_complex (b.baseChange ℝ) (s.involution.baseChange ℝ) e he
  apply IsConnectedReductive.of_fieldExtension (K := ℝ)
  apply IsConnectedReductive.of_fieldExtension (K := ℂ)
  exact hG.of_iso ((GroupScheme.baseChange j).mapIso
    (AlgebraInvolution.SchemeModel.scalarExtensionIso ℝ b s.involution))

end Definite

section Weil

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [FiniteDimensional k L]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Finite Weil restriction of the scalar extension preserves connected reductivity. -/
theorem connectedReductive_unitWeil (hG : IsConnectedReductive G) :
    IsConnectedReductive (AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)) := by
  have hL : IsConnectedReductive (AffineWeil.unitBaseChange k L G) :=
    connectedReductiveFieldExtensionStatement k L G hG
  exact AffineWeil.isConnectedReductive_restriction k L _ hL

end Weil

end Langlands.BaseChange.Unitary
