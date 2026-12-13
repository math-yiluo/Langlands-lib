import Langlands.GroupScheme.FiniteAlgebraUnitsSplitting
import Langlands.GroupScheme.Products
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.Shimura.Unitary.ComplexGroupPoints
import Langlands.Shimura.Unitary.GroupSchemeBaseChange

/-! # Reductivity from a real signature chart -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open Langlands.GroupScheme Langlands.Shimura
open AlgebraInvolution AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section MatrixChart

variable {k B : Type} [Field k] [Ring B] [Algebra k B] [Algebra k ℝ]
  {n r : ℕ} (e : ℝ ⊗[k] B ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (s : AlgebraInvolution k B)
  (he : ∀ x, e (s.baseChange ℝ x) = signatureAdjoint n r (e x))

variable (S : Type) [CommRing S] [Algebra k S] [Algebra ℂ S] [Algebra ℝ S]
  [IsScalarTower k ℝ S] [IsScalarTower ℝ ℂ S]

private local instance (priority := 1500) : Module ℝ S := (inferInstance : Algebra ℝ S).toModule

private def signaturePairChart :
    S ⊗[k] B ≃ₐ[S] Matrix (Fin n) (Fin n) S × Matrix (Fin n) (Fin n) S :=
  (baseChangeTowerEquiv k ℝ S B).trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e).trans
      (ComplexMatrix.scalarEquiv S n))

include he in
private theorem signaturePairChart_involution (x : S ⊗[k] B) :
    signaturePairChart e S (s.baseChange S x) =
      (ComplexMatrix.signatureTransposeInvolution S n r).exchange (signaturePairChart e S x) := by
  have h (z : S ⊗[ℝ] (ℝ ⊗[k] B)) :
      Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e ((s.baseChange ℝ).baseChange S z) =
        (signatureAdjoint n r).baseChange S
          (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      change a ⊗ₜ[ℝ] e (s.baseChange ℝ b) = a ⊗ₜ[ℝ] signatureAdjoint n r (e b)
      rw [he]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [signaturePairChart, AlgEquiv.trans_apply, baseChangeTowerEquiv_involution, h,
    ComplexMatrix.scalarEquiv_adjoint]
  rfl

private def signatureSimilitudesEquiv :
    (s.baseChange S).similitudes ≃* (Matrix (Fin n) (Fin n) S)ˣ × Sˣ :=
  (similitudesEquiv _ _ (signaturePairChart e S) (signaturePairChart_involution e s he S)).trans
    (ComplexMatrix.signatureTransposeInvolution S n r).exchangeSimilitudesEquiv

variable {S} {T : Type} [CommRing T] [Algebra k T] [Algebra ℂ T] [Algebra ℝ T]
  [IsScalarTower k ℝ T] [IsScalarTower ℝ ℂ T]

private theorem signatureSimilitudesEquiv_naturality (f : S →ₐ[ℂ] T)
    (g : (s.baseChange S).similitudes) :
    signatureSimilitudesEquiv e s he T
      (s.baseChangeMap (CommAlgCat.ofHom ((f.restrictScalars ℝ).restrictScalars k)) g) =
      (Matrix.GeneralLinearGroup.map f.toRingHom (signatureSimilitudesEquiv e s he S g).1,
        Units.map f.toMonoidHom (signatureSimilitudesEquiv e s he S g).2) := by
  apply Prod.ext
  · apply Units.ext
    let a := (f.restrictScalars ℝ).restrictScalars k
    change (signaturePairChart e T (changeCoefficients a (g.val.1 : S ⊗[k] B))).1 =
      (signaturePairChart e S (g.val.1 : S ⊗[k] B)).1.map f
    have h (z : S ⊗[ℝ] (ℝ ⊗[k] B)) :
        Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e
            (changeCoefficients (f.restrictScalars ℝ) z) =
          changeCoefficients (f.restrictScalars ℝ)
            (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S) e z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    simp only [signaturePairChart, AlgEquiv.trans_apply, a, baseChangeTowerEquiv_naturality, h,
      ComplexMatrix.scalarEquiv_natural]
  · exact Units.ext rfl

end MatrixChart

section GroupScheme

open CentralSimpleUnits.Splitting (baseMap coefficients sectionsAlgebra sectionsScalarTower)
attribute [local instance] sectionsAlgebra sectionsScalarTower

variable {k B : Type} [Field k] [Ring B] [Algebra k B] [Algebra k ℝ]
  {d n r : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)
  (e : ℝ ⊗[k] B ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (he : ∀ x, e (s.baseChange ℝ x) = signatureAdjoint n r (e x))

private local instance : Algebra k ℂ := Algebra.compHom ℂ (algebraMap k ℝ)

private local instance : IsScalarTower k ℝ ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl

local notation "R" => CommRingCat.of ℂ
local notation "S" => Spec R
local notation "f" => baseMap (K := k) (L := ℂ)
local notation "G" => baseChangedGroupScheme b s f
local notation "GLn" => GeneralLinear.groupScheme (Fin n) R
local notation "T₁" => (Gm S).toGrp

private local instance (U : Over S) : Algebra ℝ (coefficients (K := k) U) :=
  inferInstanceAs (Algebra ℝ (complexTestAlgebra U))

private local instance (U : Over S) : IsScalarTower ℝ ℂ (coefficients (K := k) U) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (complexTestAlgebra U))

private local instance (U : Over S) : IsScalarTower k ℝ (coefficients (K := k) U) := by
  apply IsScalarTower.of_algebraMap_eq'
  rw [IsScalarTower.algebraMap_eq k ℂ (coefficients (K := k) U),
    IsScalarTower.algebraMap_eq ℝ ℂ (coefficients (K := k) U), RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq k ℝ ℂ]

private def signatureGroupPointsEquiv (U : Over S) :
    (U ⟶ (GLn ⊗ T₁).X) ≃*
      (Matrix.GeneralLinearGroup (Fin n) Γ(U.left, ⊤)) × Γ(U.left, ⊤)ˣ :=
  (productPointsEquiv _ _ U).trans
    ((GeneralLinear.pointsEquiv _ _ U).prodCongr (Gm.pointsEquiv _ U))

set_option maxHeartbeats 4000000 in
include he in
/-- A real signature chart gives a connected reductive similitude group by
descent from a product of the general linear group and the multiplicative group. -/
theorem isConnectedReductive_of_signatureChart : IsConnectedReductive (groupScheme b s) := by
  let p (U : Over S) :=
    (baseChangedPointsEquiv b s f U).trans
      (signatureSimilitudesEquiv e s he (coefficients (K := k) U))
  have hp {U V : Over S} (a : V ⟶ U) (x : U ⟶ (G).X) :
      p V (a ≫ x) =
        (Matrix.GeneralLinearGroup.map a.left.appTop.hom (p U x).1,
          Units.map a.left.appTop.hom.toMonoidHom (p U x).2) := by
    change signatureSimilitudesEquiv e s he _
      (baseChangedPointsEquiv b s f V (a ≫ x)) = _
    rw [baseChangedPointsEquiv_naturality]
    let c : coefficients (K := k) U →ₐ[ℂ] coefficients (K := k) V :=
      { toRingHom := a.left.appTop.hom
        commutes' := fun t => (complexTestAlgebraMap a).commutes t }
    exact signatureSimilitudesEquiv_naturality e s he c _
  have hq {U V : Over S} (a : V ⟶ U) (y : U ⟶ (GLn ⊗ T₁).X) :
      signatureGroupPointsEquiv (n := n) V (a ≫ y) =
        (Matrix.GeneralLinearGroup.map a.left.appTop.hom (signatureGroupPointsEquiv U y).1,
          Units.map a.left.appTop.hom.toMonoidHom (signatureGroupPointsEquiv U y).2) := by
    simp only [signatureGroupPointsEquiv, MulEquiv.trans_apply, productPointsEquiv_naturality]
    let z := productPointsEquiv GLn T₁ U y
    change (GeneralLinear.pointsEquiv (Fin n) R V (a ≫ z.1), Gm.pointsEquiv S V (a ≫ z.2)) =
      (Matrix.GeneralLinearGroup.map a.left.appTop.hom (GeneralLinear.pointsEquiv (Fin n) R U z.1),
        Units.map a.left.appTop.hom.toMonoidHom (Gm.pointsEquiv S U z.2))
    rw [GeneralLinear.pointsEquiv_naturality, Gm.pointsEquiv_naturality]
  let i : G ≅ GLn ⊗ T₁ :=
    isoOfPointModels (fun U => Matrix.GeneralLinearGroup (Fin n) Γ(U.left, ⊤) × Γ(U.left, ⊤)ˣ)
      (fun a => (Matrix.GeneralLinearGroup.map a.left.appTop.hom).prodMap
        (Units.map a.left.appTop.hom.toMonoidHom))
      p (signatureGroupPointsEquiv (n := n)) hp hq
  apply IsConnectedReductive.of_fieldExtension (K := ℂ)
  exact IsConnectedReductive.of_iso i
    (DirectProduct.isConnectedReductive_tensor (isConnectedReductive_generalLinear ℂ (Fin n))
      isSplitTorus_gm.isConnectedReductive)

end GroupScheme

end Langlands.Shimura.AlgebraInvolution.SchemeModel
