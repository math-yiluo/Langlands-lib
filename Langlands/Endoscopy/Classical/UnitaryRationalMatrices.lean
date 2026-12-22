import Langlands.GroupScheme.Examples.SignedUnitary
import Langlands.Endoscopy.Classical.UnitaryJacquetCell
import Langlands.LocalField.PadicTowerModuleTopology
import Langlands.GroupScheme.Torus.WeilRestrictionIntegralModel
import Langlands.GroupScheme.Examples.QuasiSplitUnitaryRationalMatricesStatement

/-! # Matrix realization of rational points of the signed unitary scheme -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Algebra Topology
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.GroupScheme.SignedUnitary
open QuasiSplitUnitary (tensorCoefficientMap conjugation_involutive)
open Endoscopy.QuasiSplitUnitary (groupOf mem_groupOf_iff_conjTranspose)

variable {D : ℕ}
variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsQuadraticExtension F E]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ F (Matrix (Fin D) (Fin D) E))
  (c : E ≃ₐ[F] E)

/-- Matrix coordinates as a homomorphism into the full general linear group. -/
def matrixCoordinates (T : Over (Spec (CommRingCat.of F))) :
    (T ⟶ (groupScheme b c).X) →*
      GL (Fin D) (E ⊗[F] ((algΓ (CommRingCat.of F)).obj T).unop) :=
  (matrixPoints _ D c).subtype.comp (pointsEquiv b c T).toMonoidHom

/-- Matrix coordinates restrict by entrywise change of coefficients. -/
theorem matrixCoordinates_naturality {T T' : Over (Spec (CommRingCat.of F))}
    (a : T' ⟶ T) (x : T ⟶ (groupScheme b c).X) :
    matrixCoordinates b c T' (a ≫ x) =
      Matrix.GeneralLinearGroup.map
        (tensorCoefficientMap ((algΓ (CommRingCat.of F)).map a).unop.hom).toRingHom
          (matrixCoordinates b c T x) :=
  Units.ext (pointsEquiv_naturality b c a x)

/-- Identify the sections over the identity test object with the unitary elements of
the original matrix algebra. -/
def rationalUnitaryEquiv : rationalPoints (groupScheme b c) ≃* (involution D c).unitary :=
  (GaloisPointComparison.rationalCoeffEquiv F (groupScheme b c)).trans
    ((SchemeModel.unitaryAffinePointsEquiv b (involution D c)
      (CommAlgCat.of (CommRingCat.of F) F)).trans
      (unitaryEquiv ((involution D c).baseChange F) (involution D c)
        (Algebra.TensorProduct.lid F _) (by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul r a => simp [baseChange_tmul]
          | add x y hx hy => simp only [map_add, hx, hy])))

/-- The matrix of an actual rational point in the signed basis. -/
def rationalMatrixCoordinates : rationalPoints (groupScheme b c) →* Matrix (Fin D) (Fin D) E :=
  (Units.coeHom _).comp ((involution D c).unitary.subtype.comp
    (rationalUnitaryEquiv b c).toMonoidHom)

/-- Matrix entries distinguish rational points already over the ground field. -/
theorem rationalMatrixCoordinates_injective :
    Function.Injective (rationalMatrixCoordinates b c) := by
  intro g h e
  exact (rationalUnitaryEquiv b c).injective (Subtype.ext (Units.ext e))

/-- The two unitary conditions agree, including the choice of sesquilinear convention. -/
theorem unitary_eq_groupOf : (involution D c).unitary = groupOf c D := by
  have hc : c * c = 1 := AlgEquiv.ext (conjugation_involutive c)
  ext g
  rw [mem_unitary_iff, mem_groupOf_iff_conjTranspose c hc]
  rfl

section Topology

private theorem embedding_unitary_val {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace A] (σ : Langlands.Shimura.AlgebraInvolution R A) (hσ : Continuous σ) :
    IsEmbedding (fun x : σ.unitary => x.val.val) := by
  refine IsEmbedding.of_comp (Units.continuous_val.comp continuous_subtype_val)
    (continuous_id.prodMk (MulOpposite.continuous_op.comp hσ)) ?_
  have he : (fun a : A => (a, MulOpposite.op (σ a))) ∘ (fun x : σ.unitary => x.val.val) =
      (Units.embedProduct A) ∘ (Subtype.val : σ.unitary → Aˣ) := by
    funext x
    exact Prod.ext rfl (congrArg MulOpposite.op
      (Units.inv_eq_of_mul_eq_one_right ((σ.mem_unitary_iff x.val).mp x.property)).symm)
  exact (congrArg IsEmbedding he).mpr
    (Units.isEmbedding_embedProduct.comp IsEmbedding.subtypeVal)

private theorem embedding_unitary_lid {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace A] [ContinuousAdd A]
    [ContinuousSMul R A] [IsModuleTopology R A] (σ : Langlands.Shimura.AlgebraInvolution R A) :
    letI : TopologicalSpace (R ⊗[R] A) := moduleTopology R (R ⊗[R] A)
    IsEmbedding (fun x : (σ.baseChange R).unitary => Algebra.TensorProduct.lid R A x.val.val) := by
  let : TopologicalSpace (R ⊗[R] A) := moduleTopology R (R ⊗[R] A)
  let : ContinuousAdd (R ⊗[R] A) := IsModuleTopology.toContinuousAdd R _
  let e : (R ⊗[R] A) ≃ₜ A :=
    { toEquiv := (Algebra.TensorProduct.lid R A).toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap
        (Algebra.TensorProduct.lid R A).toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        (Algebra.TensorProduct.lid R A).symm.toLinearMap }
  exact e.isEmbedding.comp (embedding_unitary_val (σ.baseChange R)
    (IsModuleTopology.continuous_of_linearMap (σ.baseChange R).linear))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E]

omit [IsQuadraticExtension F E] [ValuativeRel F] [IsNonarchimedeanLocalField F]
  [IsTopologicalRing E] in
private theorem matrixTopology : IsModuleTopology F (Matrix (Fin D) (Fin D) E) := by
  change IsModuleTopology F (Fin D → Fin D → E)
  infer_instance

/-- The coordinate map induces the rational point topology. -/
theorem isEmbedding_rationalMatrixCoordinates :
    letI : TopologicalSpace (rationalPoints (groupScheme b c)) :=
      rationalPointTopology F (groupScheme b c).X
    IsEmbedding (rationalMatrixCoordinates b c) := by
  let := matrixTopology (F := F) (E := E) (D := D)
  let := IsModuleTopology.toContinuousSMul F (Matrix (Fin D) (Fin D) E)
  let : TopologicalSpace (rationalPoints (groupScheme b c)) :=
    rationalPointTopology F (groupScheme b c).X
  let : TopologicalSpace ((groupScheme b c).affinePoints (CommAlgCat.of (CommRingCat.of F) F)) :=
    (groupScheme b c).affinePointsTopologicalSpace _
  let : TopologicalSpace (F ⊗[F] Matrix (Fin D) (Fin D) E) := moduleTopology F _
  have h₁ : IsEmbedding (GaloisPointComparison.rationalCoeffEquiv F (groupScheme b c)) := by
    rw [show ⇑(GaloisPointComparison.rationalCoeffEquiv F (groupScheme b c)) =
      ⇑(rationalPointsAffineHomeomorph (groupScheme b c)) from
        funext (GaloisPointComparison.rationalCoeffEquiv_eq F _)]
    exact (rationalPointsAffineHomeomorph _).isEmbedding
  have h₂ := (SchemeModel.unitaryAffinePointsContinuousEquiv (S := F) b
    (involution D c)).toHomeomorph.isEmbedding
  exact (embedding_unitary_lid (involution D c)).comp (h₂.comp h₁)

/-- The rational point equivalence with the matrix group in the signed basis. -/
def rationalEquiv :
    letI : TopologicalSpace (rationalPoints (groupScheme b c)) :=
      rationalPointTopology F (groupScheme b c).X
    rationalPoints (groupScheme b c) ≃ₜ* groupOf c D := by
  letI := matrixTopology (F := F) (E := E) (D := D)
  letI := IsModuleTopology.toContinuousSMul F (Matrix (Fin D) (Fin D) E)
  letI : TopologicalSpace (rationalPoints (groupScheme b c)) :=
    rationalPointTopology F (groupScheme b c).X
  let e := (rationalUnitaryEquiv b c).trans (MulEquiv.subgroupCongr (unitary_eq_groupOf (D := D) c))
  have h : IsEmbedding (fun x : groupOf c D => x.val.val) := by
    rw [← unitary_eq_groupOf c]
    exact embedding_unitary_val _ (IsModuleTopology.continuous_of_linearMap (involution D c).linear)
  refine { e with continuous_toFun := h.continuous_iff.mpr (isEmbedding_rationalMatrixCoordinates b c).continuous
                  continuous_invFun := (isEmbedding_rationalMatrixCoordinates b c).continuous_iff.mpr ?_ }
  change Continuous (((fun x : groupOf c D => x.val.val) ∘ e) ∘ e.symm)
  simpa only [Function.comp_assoc, MulEquiv.self_comp_symm, Function.comp_id] using h.continuous

@[simp] theorem rationalEquiv_val (g : rationalPoints (groupScheme b c)) :
    (rationalEquiv b c g).val.val = rationalMatrixCoordinates b c g := rfl

end Topology

section Entries

set_option backward.isDefEq.respectTransparency false

/-- Specialize each entry of the global-section matrix on the identity test to `E`. -/
theorem rationalMatrixCoordinates_apply (g : rationalPoints (groupScheme b c)) (i j : Fin D) :
    rationalMatrixCoordinates b c g i j = WeilGm.sectionTensorEquiv (CommRingCat.of F) E
      (matrixCoordinates b c (Over.mk (𝟙 (Spec (CommRingCat.of F)))) g i j) := by
  let A := CommRingCat.of F
  let T := Over.mk (𝟙 (Spec A))
  let a := (ringTestSelfIso F).hom
  let d := (Corepresented.affineSectionsIso (R := A) (CommAlgCat.of F F)).hom.hom
  have hd (s) : d s = (Scheme.ΓSpecIso A).hom s :=
    DFunLike.congr_fun (Corepresented.affineSectionsIso_hom_ringHom
      (R := A) (CommAlgCat.of F F)) s
  change Algebra.TensorProduct.lid F (Matrix (Fin D) (Fin D) E)
      (changeCoefficients d (SchemeModel.unitaryPointsEquiv b (involution D c) _
        (a ≫ g)).val.val) i j = WeilGm.sectionTensorEquiv A E
      (tensorMatrixEquiv _ (SchemeModel.unitaryPointsEquiv b (involution D c) T g).val.val i j)
  rw [SchemeModel.unitaryPointsEquiv_naturality]
  suffices h : ∀ z : ((algΓ A).obj T).unop ⊗[F] Matrix (Fin D) (Fin D) E,
      Algebra.TensorProduct.lid F (Matrix (Fin D) (Fin D) E)
        (changeCoefficients d (changeCoefficients ((algΓ A).map a).unop.hom z)) i j =
        WeilGm.sectionTensorEquiv A E (tensorMatrixEquiv _ z i j) from h _
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    change Algebra.TensorProduct.lid F (Matrix (Fin D) (Fin D) E)
        (d (((algΓ A).map a).unop.hom r) ⊗ₜ[F] m) i j =
      WeilGm.sectionTensorEquiv A E (m i j ⊗ₜ[A] r)
    rw [Algebra.TensorProduct.lid_tmul, Matrix.smul_apply, WeilGm.sectionTensorEquiv_tmul, hd]
    change (Scheme.ΓSpecIso A).hom ((𝟙 (Spec A) : Spec A ⟶ Spec A).appTop r) • m i j = _
    simp
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]

end Entries
end Langlands.GroupScheme.SignedUnitary
