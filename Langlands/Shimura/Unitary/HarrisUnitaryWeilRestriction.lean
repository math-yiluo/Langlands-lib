import Langlands.GroupScheme.AffinePointComparison
import Langlands.GroupScheme.AffineWeilRestriction
import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Langlands.Shimura.Unitary.UnitaryLocalPoints

/-! # The rational unitary group as a restriction of scalars -/

noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ R A) (σ : AlgebraInvolution R A)

/-- On an affine algebra test, a point is a unitary element of the scalar extension. -/
def unitaryAffinePointsEquiv (S : CommAlgCat R) :
    (unitaryGroupScheme b σ).affinePoints S ≃* (σ.baseChange S).unitary :=
  (unitaryPointsEquiv b σ ((algSpec (CommRingCat.of R)).obj (op S))).trans
    (σ.unitaryMapEquiv (Corepresented.affineSectionsAlgEquiv (R := CommRingCat.of R) S))

private theorem unitaryAffinePointsEquiv_inclusion (S : CommAlgCat R)
    (x : (unitaryGroupScheme b σ).affinePoints S) :
    (σ.baseChange S).unitaryInclusion (unitaryAffinePointsEquiv b σ S x) =
      affinePointsEquiv b σ S (x ≫ (unitaryInclusion b σ).hom.hom) := by
  let e := Corepresented.affineSectionsIso (R := CommRingCat.of R) S
  refine (AlgebraInvolution.unitaryMap_inclusion σ e.hom.hom _).trans ?_
  refine (congrArg (σ.pointsMap e.hom.hom)
    (unitaryInclusion_points b σ _ x)).trans ?_
  exact Corepresented.map_affineSectionsIso_pointsEquiv (R := CommRingCat.of R)
    σ.similitudeFunctor (σ.similitudeCorepresentableBy b) S _

/-- The affine comparison commutes with the original coefficient maps. -/
theorem unitaryAffinePointsEquiv_naturality {S S' : CommAlgCat R} (f : S ⟶ S')
    (x : (unitaryGroupScheme b σ).affinePoints S) :
    unitaryAffinePointsEquiv b σ S' ((unitaryGroupScheme b σ).affinePointMap f x) =
      σ.unitaryMap f.hom (unitaryAffinePointsEquiv b σ S x) := by
  apply (σ.baseChange S').unitaryInclusion_injective
  rw [unitaryAffinePointsEquiv_inclusion, AlgebraInvolution.unitaryMap_inclusion,
    unitaryAffinePointsEquiv_inclusion, GroupScheme.affinePointMap_apply, Category.assoc,
    affinePointsEquiv_naturality]
  rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField AlgebraInvolution

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- The unitary group of the actual algebra with involution over its totally real field. -/
abbrev totallyRealUnitaryGroupScheme : GroupScheme (Spec (CommRingCat.of E)) :=
  SchemeModel.unitaryGroupScheme D.totallyRealBasis D.involution

private def weilTensorEquiv (S : Type) [CommRing S] [Algebra ℚ S] :
    (E ⊗[ℚ] S) ⊗[E] A ≃+* S ⊗[ℚ] A := by
  let e : A ⊗[ℚ] S ≃ₐ[E] A ⊗[E] (E ⊗[ℚ] S) :=
    AlgEquiv.ofLinearEquiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ E E A S).symm
      (by simp [Algebra.TensorProduct.one_def])
      (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))
  exact (Algebra.TensorProduct.comm E (E ⊗[ℚ] S) A).toRingEquiv.trans
    (e.symm.toRingEquiv.trans (Algebra.TensorProduct.comm ℚ A S).toRingEquiv)

omit [IsTotallyReal E] in
@[simp] private theorem weilTensorEquiv_tmul {S : Type} [CommRing S] [Algebra ℚ S]
    (l : E) (s : S) (x : A) :
    weilTensorEquiv (E := E) (A := A) S ((l ⊗ₜ[ℚ] s) ⊗ₜ[E] x) = s ⊗ₜ[ℚ] (l • x) := by
  change (Algebra.TensorProduct.comm ℚ A S)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ E E A S (x ⊗ₜ[E] (l ⊗ₜ[ℚ] s))) = _
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul]

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem weilTensorEquiv_involution (S : Type) [CommRing S] [Algebra ℚ S]
    (x : (E ⊗[ℚ] S) ⊗[E] A) :
    weilTensorEquiv (E := E) (A := A) S (D.involution.baseChange (E ⊗[ℚ] S) x) =
      D.rationalInvolution.baseChange S (weilTensorEquiv (E := E) (A := A) S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul l s =>
      rw [AlgebraInvolution.baseChange_tmul, weilTensorEquiv_tmul, weilTensorEquiv_tmul,
        AlgebraInvolution.baseChange_tmul]
      change s ⊗ₜ[ℚ] (l • D.involution a) = s ⊗ₜ[ℚ] D.involution (l • a)
      rw [AlgebraInvolution.apply_smul]

omit [IsTotallyReal E] in
private theorem weilTensorEquiv_naturality {S T : Type} [CommRing S] [CommRing T]
    [Algebra ℚ S] [Algebra ℚ T] (f : S →ₐ[ℚ] T) (x : (E ⊗[ℚ] S) ⊗[E] A) :
    weilTensorEquiv (E := E) (A := A) T
      (changeCoefficients (Algebra.TensorProduct.lTensor (S := E) E f) x) =
      changeCoefficients f (weilTensorEquiv (E := E) (A := A) S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul l s => simp

private def rationalsInvolution {S B : Type} [CommRing S] [Ring B] [Algebra ℚ S]
    [Algebra S B] [Algebra ℚ B] [IsScalarTower ℚ S B] (σ : AlgebraInvolution S B) :
    AlgebraInvolution ℚ B where
  linear := σ.linear.restrictScalars ℚ
  map_one := σ.map_one
  map_mul := σ.map_mul
  involutive := σ.involutive

private def weilUnitaryEquiv (S : Type) [CommRing S] [Algebra ℚ S] :
    (D.involution.baseChange (E ⊗[ℚ] S)).unitary ≃* (D.rationalInvolution.baseChange S).unitary :=
  AlgebraInvolution.unitaryEquiv
    (rationalsInvolution (D.involution.baseChange (E ⊗[ℚ] S)))
    (rationalsInvolution (D.rationalInvolution.baseChange S))
    (AlgEquiv.ofRingEquiv (f := weilTensorEquiv (E := E) (A := A) S)
      (weilTensorEquiv (E := E) (A := A) S).toRingHom.map_rat_algebraMap)
    (weilTensorEquiv_involution D S)

local notation "Ue" => D.totallyRealUnitaryGroupScheme
local notation "Wr" => AffineWeil.groupScheme ℚ E D.totallyRealUnitaryGroupScheme
local notation "Uq" => D.rationalUnitaryGroupScheme

/-- The Weil restriction comparison of the two unitary groups on affine test algebras. -/
def rationalUnitaryWeilAffinePointsEquiv (S : CommAlgCat ℚ) :
    (Wr).affinePoints S ≃* (Uq).affinePoints S :=
  (AffineWeil.pointsEquiv ℚ E Ue S).trans <|
    (SchemeModel.unitaryAffinePointsEquiv D.totallyRealBasis D.involution
      ((AffineWeil.tensorFunctor ℚ E).obj S)).trans <|
    (weilUnitaryEquiv D S).trans (D.rationalUnitaryAffinePointsEquiv S).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private theorem rationalUnitaryWeilAffinePointsEquiv_naturality {S S' : CommAlgCat ℚ}
    (f : S ⟶ S') (x : (Wr).affinePoints S) :
    D.rationalUnitaryWeilAffinePointsEquiv S' ((Wr).affinePointMap f x) =
      (Uq).affinePointMap f (D.rationalUnitaryWeilAffinePointsEquiv S x) := by
  apply (D.rationalUnitaryAffinePointsEquiv S').injective
  rw [D.rationalUnitaryAffinePointsEquiv_naturality]
  simp only [rationalUnitaryWeilAffinePointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  let g := (AffineWeil.tensorFunctor ℚ E).map f
  let y := AffineWeil.pointsEquiv ℚ E Ue S x
  have hw :
      AffineWeil.pointsEquiv ℚ E Ue S' ((Wr).affinePointMap f x) =
        (Ue).affinePointMap g y :=
    Corepresented.affinePointsEquiv_naturality (AffineWeil.pointFunctor ℚ E Ue)
      (AffineWeil.corepresentableBy ℚ E Ue) f x
  have he := (congrArg (SchemeModel.unitaryAffinePointsEquiv D.totallyRealBasis D.involution
    ((AffineWeil.tensorFunctor ℚ E).obj S')) hw).trans
      (SchemeModel.unitaryAffinePointsEquiv_naturality D.totallyRealBasis D.involution g y)
  refine (congrArg (weilUnitaryEquiv D S') he).trans ?_
  apply Subtype.ext
  apply Units.ext
  exact weilTensorEquiv_naturality f.hom _

set_option maxRecDepth 4096 in
private def rationalUnitaryWeilPointsIso :
    (Wr).affinePointFunctor ≅ (Uq).affinePointFunctor :=
  NatIso.ofComponents (fun S => (D.rationalUnitaryWeilAffinePointsEquiv S).toGrpIso) (by
    intro S S' f
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    exact rationalUnitaryWeilAffinePointsEquiv_naturality D f x)

/-- The rational unitary group is the Weil restriction of the unitary group over the totally real
field. -/
def rationalUnitaryWeilRestrictionIso : Wr ≅ Uq :=
  AffinePointComparison.iso (rationalUnitaryWeilPointsIso D)

set_option maxRecDepth 4096 in
/-- The group-scheme isomorphism induces the stated tensor comparison on affine points. -/
theorem rationalUnitaryWeilRestrictionIso_hom_points (S : CommAlgCat ℚ) (x : (Wr).affinePoints S) :
    x ≫ D.rationalUnitaryWeilRestrictionIso.hom.hom.hom =
      D.rationalUnitaryWeilAffinePointsEquiv S x :=
  AffinePointComparison.iso_hom_points (rationalUnitaryWeilPointsIso D) S x

end Langlands.Shimura.CentralSimpleUnitaryData
