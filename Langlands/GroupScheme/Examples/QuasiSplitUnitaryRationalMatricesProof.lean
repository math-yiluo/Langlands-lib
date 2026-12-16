import Langlands.GroupScheme.Torus.WeilRestrictionIntegralModel
import Langlands.GroupScheme.Examples.QuasiSplitUnitaryRationalMatricesStatement

/-! # Rational point comparison for the hyperbolic unitary plane -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Algebra Topology
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.GroupScheme.QuasiSplitUnitary

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsQuadraticExtension F E]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ F (Matrix (Fin 2) (Fin 2) E))
  (c : E ≃ₐ[F] E)

/-- Matrix entries distinguish rational points already over the ground field. -/
theorem rationalMatrixCoordinates_injective :
    Function.Injective (rationalMatrixCoordinates b c) := by
  intro g h e
  exact (rationalUnitaryEquiv b c).injective (Subtype.ext (Units.ext e))

/-- The matrix of a rational point satisfies the full unitary equation. -/
theorem rationalMatrixCoordinates_mul_adjoint (g : rationalPoints (groupScheme b c)) :
    rationalMatrixCoordinates b c g * adjoint c (rationalMatrixCoordinates b c g) = 1 :=
  ((involution c).mem_unitary_iff _).mp (rationalUnitaryEquiv b c g).property

/-- The unitary equation suffices for a matrix to come from a rational point. -/
theorem mem_range_rationalMatrixCoordinates (m : Matrix (Fin 2) (Fin 2) E) :
    m ∈ Set.range (rationalMatrixCoordinates b c) ↔ m * adjoint c m = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact rationalMatrixCoordinates_mul_adjoint b c g
  · intro hm
    let u : (Matrix (Fin 2) (Fin 2) E)ˣ := ⟨m, adjoint c m, hm, mul_eq_one_comm.mp hm⟩
    let x : (involution c).unitary := ⟨u, ((involution c).mem_unitary_iff u).mpr hm⟩
    refine ⟨(rationalUnitaryEquiv b c).symm x, ?_⟩
    exact congrArg (fun y : (involution c).unitary => y.val.val)
      ((rationalUnitaryEquiv b c).apply_symm_apply x)

/-- Inversion in these coordinates is the adjoint for the antidiagonal form. -/
theorem rationalMatrixCoordinates_inv (g : rationalPoints (groupScheme b c)) :
    rationalMatrixCoordinates b c g⁻¹ = adjoint c (rationalMatrixCoordinates b c g) := by
  change (rationalUnitaryEquiv b c g⁻¹).val.val = _
  rw [map_inv]
  exact Units.inv_eq_of_mul_eq_one_right (rationalMatrixCoordinates_mul_adjoint b c g)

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

/-- The topology of rational points is induced by the matrix over the spectral extension. -/
theorem isEmbedding_rationalMatrixCoordinates :
    letI : TopologicalSpace (rationalPoints (groupScheme b c)) :=
      rationalPointTopology F (groupScheme b c).X
    letI := Langlands.LocalField.FiniteExtension.normedField F E
    IsEmbedding (rationalMatrixCoordinates b c) := by
  let := Langlands.LocalGalois.localNormedField F
  let := Langlands.LocalGalois.localNormedField_complete F
  let := Langlands.LocalField.FiniteExtension.normedField F E
  let := Langlands.LocalField.FiniteExtension.normedAlgebra F E
  let : IsModuleTopology F (Matrix (Fin 2) (Fin 2) E) := isModuleTopologyOfFiniteDimensional
  let : TopologicalSpace (rationalPoints (groupScheme b c)) :=
    rationalPointTopology F (groupScheme b c).X
  let : TopologicalSpace ((groupScheme b c).affinePoints (CommAlgCat.of (CommRingCat.of F) F)) :=
    (groupScheme b c).affinePointsTopologicalSpace _
  let : TopologicalSpace (F ⊗[F] Matrix (Fin 2) (Fin 2) E) := moduleTopology F _
  have h₁ : IsEmbedding (GaloisPointComparison.rationalCoeffEquiv F (groupScheme b c)) := by
    rw [show ⇑(GaloisPointComparison.rationalCoeffEquiv F (groupScheme b c)) =
      ⇑(rationalPointsAffineHomeomorph (groupScheme b c)) from
        funext (GaloisPointComparison.rationalCoeffEquiv_eq F _)]
    exact (rationalPointsAffineHomeomorph _).isEmbedding
  have h₂ := (SchemeModel.unitaryAffinePointsContinuousEquiv (S := F) b
    (involution c)).toHomeomorph.isEmbedding
  exact (embedding_unitary_lid (involution c)).comp (h₂.comp h₁)

end Topology

section Entries

set_option backward.isDefEq.respectTransparency false

/-- Specialize each entry of the global-section matrix on the identity test to `E`. -/
theorem rationalMatrixCoordinates_apply (g : rationalPoints (groupScheme b c)) (i j : Fin 2) :
    rationalMatrixCoordinates b c g i j = WeilGm.sectionTensorEquiv (CommRingCat.of F) E
      (matrixCoordinates b c (Over.mk (𝟙 (Spec (CommRingCat.of F)))) g i j) := by
  let A := CommRingCat.of F
  let T := Over.mk (𝟙 (Spec A))
  let a := (ringTestSelfIso F).hom
  let d := (Corepresented.affineSectionsIso (R := A) (CommAlgCat.of F F)).hom.hom
  have hd (s) : d s = (Scheme.ΓSpecIso A).hom s :=
    DFunLike.congr_fun (Corepresented.affineSectionsIso_hom_ringHom
      (R := A) (CommAlgCat.of F F)) s
  change Algebra.TensorProduct.lid F (Matrix (Fin 2) (Fin 2) E)
      (changeCoefficients d (SchemeModel.unitaryPointsEquiv b (involution c) _
        (a ≫ g)).val.val) i j = WeilGm.sectionTensorEquiv A E
      (tensorMatrixEquiv _ (SchemeModel.unitaryPointsEquiv b (involution c) T g).val.val i j)
  rw [SchemeModel.unitaryPointsEquiv_naturality]
  suffices h : ∀ z : ((algΓ A).obj T).unop ⊗[F] Matrix (Fin 2) (Fin 2) E,
      Algebra.TensorProduct.lid F (Matrix (Fin 2) (Fin 2) E)
        (changeCoefficients d (changeCoefficients ((algΓ A).map a).unop.hom z)) i j =
        WeilGm.sectionTensorEquiv A E (tensorMatrixEquiv _ z i j) from h _
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r m =>
    change Algebra.TensorProduct.lid F (Matrix (Fin 2) (Fin 2) E)
        (d (((algΓ A).map a).unop.hom r) ⊗ₜ[F] m) i j =
      WeilGm.sectionTensorEquiv A E (m i j ⊗ₜ[A] r)
    rw [Algebra.TensorProduct.lid_tmul, Matrix.smul_apply, WeilGm.sectionTensorEquiv_tmul, hd]
    change (Scheme.ΓSpecIso A).hom ((𝟙 (Spec A) : Spec A ⟶ Spec A).appTop r) • m i j = _
    simp
  | add x y hx hy => simp only [map_add, Matrix.add_apply, hx, hy]

/-- Rational points of the diagonal subgroup have exactly the two off-diagonal zeros. -/
theorem mem_diagonal_iff_rationalMatrixCoordinates (g : rationalPoints (groupScheme b c)) :
    g ∈ (diagonal b c).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) ↔
      rationalMatrixCoordinates b c g 0 1 = 0 ∧ rationalMatrixCoordinates b c g 1 0 = 0 := by
  simp only [mem_diagonal, rationalMatrixCoordinates_apply, EmbeddingLike.map_eq_zero_iff]

/-- Entry conditions for the upper unipotent subgroup on rational points. -/
theorem mem_upperUnipotent_iff_rationalMatrixCoordinates
    (g : rationalPoints (groupScheme b c)) :
    g ∈ (upperUnipotent b c).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) ↔
      rationalMatrixCoordinates b c g 1 0 = 0 ∧ rationalMatrixCoordinates b c g 0 0 = 1 ∧
        rationalMatrixCoordinates b c g 1 1 = 1 := by
  simp only [mem_upperUnipotent, rationalMatrixCoordinates_apply, EmbeddingLike.map_eq_zero_iff,
    EmbeddingLike.map_eq_one_iff]

/-- Entry conditions for the lower unipotent subgroup on rational points. -/
theorem mem_lowerUnipotent_iff_rationalMatrixCoordinates
    (g : rationalPoints (groupScheme b c)) :
    g ∈ (lowerUnipotent b c).carrier (Over.mk (𝟙 (Spec (CommRingCat.of F)))) ↔
      rationalMatrixCoordinates b c g 0 1 = 0 ∧ rationalMatrixCoordinates b c g 0 0 = 1 ∧
        rationalMatrixCoordinates b c g 1 1 = 1 := by
  simp only [mem_lowerUnipotent, rationalMatrixCoordinates_apply, EmbeddingLike.map_eq_zero_iff,
    EmbeddingLike.map_eq_one_iff]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The split cocharacter acts with the two weights `1` and `-1`. -/
theorem rationalMatrixCoordinates_cocharacter
    (t : rationalPoints (Gm (Spec (CommRingCat.of F))).toGrp) :
    let a : F := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F))) t).val
    rationalMatrixCoordinates b c (rationalPoints.map (cocharacter b c) t) =
      !![algebraMap F E a, 0; 0, (algebraMap F E a)⁻¹] := by
  let A := CommRingCat.of F
  let T := Over.mk (𝟙 (Spec A))
  let R := ((algΓ A).obj T).unop
  have he (r : R) : WeilGm.sectionTensorEquiv A E (algebraMap R (E ⊗[F] R) r) =
      algebraMap F E ((Scheme.ΓSpecIso A).hom r) := by
    change WeilGm.sectionTensorEquiv A E ((1 : E) ⊗ₜ[A] r) = _
    rw [WeilGm.sectionTensorEquiv_tmul]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  intro a
  ext i j
  rw [rationalMatrixCoordinates_apply, rationalPoints.map_apply]
  change WeilGm.sectionTensorEquiv A E
    ((pointsEquiv b c T (t ≫ (weightCocharacter b c 1).hom.hom)).val.val i j) = _
  rw [pointsEquiv_weightCocharacter, diagonalUnitary_val]
  fin_cases i <;> fin_cases j <;> simp [weights]
  · exact he (Gm.pointsEquiv _ T t).val
  · refine (he (Gm.pointsEquiv _ T t)⁻¹.val).trans ?_
    let u : Fˣ := Gm.affinePointsEquiv (𝟙 (Spec A)) t
    change algebraMap F E (↑u⁻¹ : F) = (algebraMap F E (↑u : F))⁻¹
    simp

end Entries

/-- The full rational matrix description of the quasi-split unitary plane. -/
theorem rationalMatrices : RationalMatricesStatement.{u} := by
  intro F E _ _ _ _ _ _ _ κ _ b c _
  exact ⟨isEmbedding_rationalMatrixCoordinates b c, mem_range_rationalMatrixCoordinates b c,
    rationalMatrixCoordinates_inv b c, mem_diagonal_iff_rationalMatrixCoordinates b c,
    mem_upperUnipotent_iff_rationalMatrixCoordinates b c,
    mem_lowerUnipotent_iff_rationalMatrixCoordinates b c, rationalMatrixCoordinates_cocharacter b c⟩

end Langlands.GroupScheme.QuasiSplitUnitary
