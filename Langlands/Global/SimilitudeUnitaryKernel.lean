import Langlands.Global.SimilitudeNormMultiplierHom
import Langlands.GroupScheme.AffineWeilDynamics
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.Examples.UnitaryAlgebraGroupScheme

/-! # The norm-multiplier kernel as a restriction of scalars -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.CentralSimple Langlands.GroupScheme Langlands.Shimura
open Langlands.GroupScheme.Quaternionic
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped TensorProduct CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.UnitaryAlgebra

variable {F E B : Type u} [Field F] [Field E] [Algebra F E]
  [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
  [FiniteDimensional F E] [FiniteDimensional E B] [FiniteDimensional F B]
  [Algebra.IsCentral E B] [IsSimpleRing B]

/-- The underlying special unitary scheme is affine. -/
instance isAffine_groupScheme (τ : FirstKindInvolution F B) :
    IsAffine (groupScheme E τ).X.left :=
  isAffine_of_isAffineHom (groupScheme E τ).X.hom

/-- The special unitary equations cut out a finite-type subgroup of the
finite algebra's unit group. -/
instance locallyOfFiniteType_groupScheme (τ : FirstKindInvolution F B) :
    LocallyOfFiniteType (groupScheme E τ).X.hom := by
  rw [← (Corepresented.cutHom (isCutOutBy E τ)).hom.hom.w]
  infer_instance

end Langlands.GroupScheme.UnitaryAlgebra

namespace Langlands.CentralSimple.UnitaryPoints

section Coefficients

variable {F E B R S : Type u} [Field F] [Field E] [Algebra F E]
  [Ring B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
  [FiniteDimensional F E] [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]

private def specialUnitaryCoeffEquiv (τ : FirstKindInvolution F B) (e : R ≃ₐ[F] S) :
    specialUnitaryPoints E τ R ≃* specialUnitaryPoints E τ S where
  toFun := specialUnitaryMap E τ e.toAlgHom
  invFun := specialUnitaryMap E τ e.symm.toAlgHom
  left_inv x := by
    apply Subtype.ext
    apply Units.ext
    let c := Algebra.TensorProduct.congr e (AlgEquiv.refl : B ≃ₐ[F] B)
    exact c.symm_apply_apply (x.val : R ⊗[F] B)
  right_inv x := by
    apply Subtype.ext
    apply Units.ext
    let c := Algebra.TensorProduct.congr e (AlgEquiv.refl : B ≃ₐ[F] B)
    exact c.apply_symm_apply (x.val : S ⊗[F] B)
  map_mul' := (specialUnitaryMap E τ e.toAlgHom).map_mul

end Coefficients

variable {k F E B : Type u} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [FiniteDimensional k F] [FiniteDimensional F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra k B] [Algebra F B] [Algebra E B]
  [IsScalarTower k F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [FiniteDimensional F B] [Algebra.IsCentral E B] [IsSimpleRing B]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ k B)
  (σ : AlgebraInvolution k B) (τ : AlgebraInvolution F B)
  (h : ∀ a : B, σ a = τ a)
  (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))

local notation "Base" => Spec (CommRingCat.of k)
local notation "SU" => UnitaryAlgebra.groupScheme E (asFirstKind τ)
local notation "f" => restrictedNormMultiplierHom b σ τ h hτ
local notation "sections" => AffineWeil.sectionAlgebra k

omit [FiniteDimensional F B] in
private theorem restrictedKernelPointsEquiv_val (T : Over Base)
    (x : T ⟶ (kernel f).X) :
    (((restrictedNormMultiplierKernelPointsEquiv b σ τ h hτ T x :
        ((F ⊗[k] sections T) ⊗[F] B)ˣ)) : (F ⊗[k] sections T) ⊗[F] B) =
      tensorEquiv k F B (sections T)
        ((AlgebraInvolution.SchemeModel.pointsEquiv b σ T
          (x ≫ (kernelι f).hom.hom)).val.1 : sections T ⊗[k] B) := rfl

omit [FiniteDimensional F B] in
private theorem restrictedKernelPointsEquiv_naturality {T T' : Over Base}
    (a : T' ⟶ T) (x : T ⟶ (kernel f).X) :
    restrictedNormMultiplierKernelPointsEquiv b σ τ h hτ T' (a ≫ x) =
      specialUnitaryMap E (asFirstKind τ)
        ((AffineWeil.tensorFunctor k F).map ((algΓ (CommRingCat.of k)).map a).unop).hom
        (restrictedNormMultiplierKernelPointsEquiv b σ τ h hτ T x) := by
  apply Subtype.ext
  apply Units.ext
  rw [restrictedKernelPointsEquiv_val, specialUnitaryMap_val, restrictedKernelPointsEquiv_val,
    Category.assoc, AlgebraInvolution.SchemeModel.pointsEquiv_naturality]
  exact tensorEquiv_naturality k F B ((algΓ (CommRingCat.of k)).map a).unop.hom _

private def kernelWeilPointsEquiv (T : Over Base) :
    (T ⟶ (kernel f).X) ≃* (T ⟶ (AffineWeil.groupScheme k F SU).X) :=
  (restrictedNormMultiplierKernelPointsEquiv b σ τ h hτ T).trans <|
    (specialUnitaryCoeffEquiv (E := E) (asFirstKind τ)
      (Corepresented.affineSectionsAlgEquiv (AffineWeil.tensorAlgebra k F T)).symm).trans <|
    (UnitaryAlgebra.pointsEquiv E (asFirstKind τ) (AffineWeil.tensorTest k F T)).symm.trans
      (AffineWeil.testPointsEquiv k F SU T).symm

private theorem kernelWeilPointsEquiv_naturality {T T' : Over Base}
    (a : T' ⟶ T) (x : T ⟶ (kernel f).X) :
    kernelWeilPointsEquiv b σ τ h hτ T' (a ≫ x) =
      a ≫ kernelWeilPointsEquiv b σ τ h hτ T x := by
  apply (AffineWeil.testPointsEquiv k F SU T').injective
  rw [AffineWeil.testPointsEquiv_naturality]
  apply (UnitaryAlgebra.pointsEquiv E (asFirstKind τ) (AffineWeil.tensorTest k F T')).injective
  rw [UnitaryAlgebra.pointsEquiv_naturality]
  simp only [kernelWeilPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    restrictedKernelPointsEquiv_naturality]
  let d := (AffineWeil.tensorFunctor k F).map ((algΓ (CommRingCat.of k)).map a).unop
  let e := Corepresented.affineSectionsIso (AffineWeil.tensorAlgebra k F T)
  let e' := Corepresented.affineSectionsIso (AffineWeil.tensorAlgebra k F T')
  let r := ((algΓ (CommRingCat.of F)).map (AffineWeil.tensorTestMap k F a)).unop
  have hr : r.hom.comp e.inv.hom = e'.inv.hom.comp d.hom :=
    congrArg CommAlgCat.Hom.hom (Corepresented.affineSectionsIso_inv_naturality d)
  let z : (F ⊗[k] sections T) ⊗[F] B :=
    (restrictedNormMultiplierKernelPointsEquiv b σ τ h hτ T x).val
  apply Subtype.ext
  apply Units.ext
  change Algebra.TensorProduct.map e'.inv.hom (AlgHom.id F B)
      (Algebra.TensorProduct.map d.hom (AlgHom.id F B) z) =
    Algebra.TensorProduct.map r.hom (AlgHom.id F B)
      (Algebra.TensorProduct.map e.inv.hom (AlgHom.id F B) z)
  calc
    _ = Algebra.TensorProduct.map (e'.inv.hom.comp d.hom) (AlgHom.id F B) z :=
      (congrArg (fun m => m z)
        (Algebra.TensorProduct.map_comp (R := F) e'.inv.hom d.hom
          (AlgHom.id F B) (AlgHom.id F B))).symm
    _ = Algebra.TensorProduct.map (r.hom.comp e.inv.hom) (AlgHom.id F B) z := by rw [hr]
    _ = _ := congrArg (fun m => m z)
      (Algebra.TensorProduct.map_comp (R := F) r.hom e.inv.hom
        (AlgHom.id F B) (AlgHom.id F B))

/-- The kernel of the scheme norm and multiplier is the restriction of
scalars of the special unitary group over the fixed field. -/
def restrictedNormMultiplierKernelIso :
    kernel f ≅ AffineWeil.groupScheme k F SU :=
  isoOfPoints (kernelWeilPointsEquiv b σ τ h hτ) (kernelWeilPointsEquiv_naturality b σ τ h hτ)

end Langlands.CentralSimple.UnitaryPoints
