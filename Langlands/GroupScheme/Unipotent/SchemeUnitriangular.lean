import Langlands.GroupScheme.Unipotent.HopfUnitriangular
import Langlands.GroupScheme.Rational.UnipotentCompactSubgroups
import Langlands.GroupScheme.HomogeneousCharacterCoordinates
import Langlands.GroupScheme.Lie.RepresentationDifferential

/-!
# The unitriangular representation of an affine group scheme

For an affine group scheme `U` over a field `F` with Hopf algebra of coordinates `A`, a matrix
`M` of unitriangular coefficients of `A` defines a closed matrix representation
`ρ : U ⟶ GL_n`. On points with values in an `F`-algebra `S`, the matrix of a point `x` is
`M` evaluated by the algebra map `A → S` attached to `x`; every algebra map arises from a
point, and an endomorphism of `U` acts through its pullback on `A`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Unipotent

variable {F : Type u} [Field F] {U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom U.X.hom]

local instance : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom

local instance {r : ℕ} :
    IsAffineHom (GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)).X.hom :=
  GeneralLinear.isAffineHom_groupScheme (Fin r) (CommRingCat.of F)

variable (U) in
/-- Evaluation of the coordinate algebra at a point with values in an algebra `S`. -/
def affinePointHom (S : CommAlgCat (CommRingCat.of F)) (x : U.affinePoints S) :
    AffineCoordinates.algebra U →ₐ[CommRingCat.of F] S :=
  (Corepresented.affineSectionsIso S).hom.hom.comp (AffineCoordinates.pointAlgebraHom U _ x)

/-- Every algebra map out of the coordinates is evaluation at a point. -/
theorem affinePointHom_algPoint (S : CommAlgCat (CommRingCat.of F))
    (φ : AffineCoordinates.algebra U ⟶ S) :
    affinePointHom U S (AffineCoordinates.algPoint U φ) = φ.hom := by
  rw [affinePointHom, AffineCoordinates.pointAlgebraHom_algPoint, ← AlgHom.comp_assoc]
  ext z
  change ((Corepresented.affineSectionsIso S).inv ≫ (Corepresented.affineSectionsIso S).hom).hom
    (φ.hom z) = φ.hom z
  rw [Iso.inv_hom_id]
  rfl

/-- A homomorphism of group schemes acts on evaluations through its coordinate pullback. -/
theorem affinePointHom_comp {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    (f : U ⟶ H) (S : CommAlgCat (CommRingCat.of F)) (x : U.affinePoints S) :
    affinePointHom H S (x ≫ f.hom.hom) =
      (affinePointHom U S x).comp (AffineHomImageHopfAdapter.pullback f).hom.toAlgHom := by
  rw [affinePointHom, affinePointHom, AffineHomImageHopfAdapter.pointAlgebraHom_pullback]
  rfl

namespace UnitriangularCoefficients

variable {n : ℕ} (K : UnitriangularCoefficients F (AffineCoordinates.hopfAlgebra U) n)

/-- The coefficient matrix, with entries in the affine coordinate algebra. -/
abbrev coordMatrix : Matrix (Fin n) (Fin n) (AffineCoordinates.algebra U) := K.M

theorem comul_coordMatrix (i j : Fin n) :
    AffineLinearEmbedding.comul (AffineCoordinates.corepresentation U) (K.coordMatrix i j) =
      ∑ l, K.coordMatrix i l ⊗ₜ[CommRingCat.of F] K.coordMatrix l j :=
  (LinearMap.congr_fun (AffineCoordinates.corepresentation_comul U) (K.M i j)).trans
    (K.comul_apply i j)

theorem counit_coordMatrix (i j : Fin n) :
    AffineLinearEmbedding.counit (AffineCoordinates.corepresentation U) (K.coordMatrix i j) =
      (1 : Matrix (Fin n) (Fin n) (CommRingCat.of F)) i j := by
  rw [Matrix.one_apply]
  exact (LinearMap.congr_fun (AffineCoordinates.corepresentation_counit U) (K.M i j)).trans
    (K.counit_apply i j)

/-- The matrix representation defined by the coefficients. -/
def rep : MatrixRepresentation U (Fin n) :=
  (AffineCoordinates.groupSchemeIso U).inv ≫
    AffineLinearEmbedding.toGLHom (AffineCoordinates.corepresentation U) K.coordMatrix
      K.comul_coordMatrix K.counit_coordMatrix

/-- The representation is a closed immersion, since the coefficients generate. -/
theorem isClosedSubgroup_rep : IsClosedSubgroup K.rep := by
  have hmodel := AffineLinearEmbedding.isClosedSubgroup_toGLHom
    (AffineCoordinates.corepresentation U) K.coordMatrix K.comul_coordMatrix
    K.counit_coordMatrix K.adjoin_eq_top
  have : IsIso (AffineCoordinates.groupSchemeIso U).inv.hom.hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map
      (AffineCoordinates.groupSchemeIso U).inv.hom.hom))
  have : IsClosedImmersion (AffineLinearEmbedding.toGLHom (AffineCoordinates.corepresentation U)
      K.coordMatrix K.comul_coordMatrix K.counit_coordMatrix).hom.hom.left := hmodel
  change IsClosedImmersion ((AffineCoordinates.groupSchemeIso U).inv.hom.hom.left ≫
    (AffineLinearEmbedding.toGLHom (AffineCoordinates.corepresentation U) K.coordMatrix
      K.comul_coordMatrix K.counit_coordMatrix).hom.hom.left)
  infer_instance

/-- The matrix of an `S`-valued point is the coefficient matrix evaluated at the point. -/
theorem affineMatrix_rep (S : CommAlgCat (CommRingCat.of F)) (x : U.affinePoints S) :
    (K.rep.affineMatrix S x : Matrix (Fin n) (Fin n) S) =
      K.coordMatrix.map (affinePointHom U S x) := by
  ext i j
  have h := congrArg (fun g => (Units.val g) i j) (K.rep.pointMatrix_eq_affineMatrix S x)
  simp only [Matrix.GeneralLinearGroup.map_apply] at h
  rw [rep, pointMatrix_toGLHom_apply] at h
  rw [Matrix.map_apply, affinePointHom, AlgHom.comp_apply, h]
  change _ = ((Corepresented.affineSectionsIso S).inv ≫ (Corepresented.affineSectionsIso S).hom).hom
    _
  rw [Iso.inv_hom_id]
  rfl

theorem mono_rep : Mono K.rep.hom.hom := by
  have : IsClosedImmersion K.rep.hom.hom.left := K.isClosedSubgroup_rep
  exact Over.mono_of_mono_left _

/-- The representation is injective on `S`-valued points. -/
theorem affineMatrix_rep_injective (S : CommAlgCat (CommRingCat.of F)) :
    Function.Injective (K.rep.affineMatrix S) := by
  have := K.mono_rep
  intro x y h
  exact (cancel_mono K.rep.hom.hom).1
    ((GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of F) S).injective h)

/-- Matrices of points solve the unitriangular equations. -/
theorem affineMatrix_rep_mem_points (S : CommAlgCat (CommRingCat.of F)) (x : U.affinePoints S) :
    (K.rep.affineMatrix S x : Matrix (Fin n) (Fin n) S) ∈ K.equations.points S := by
  rw [K.affineMatrix_rep]
  exact K.map_mem_points (affinePointHom U S x)

/-- Every solution of the unitriangular equations is the matrix of a point. -/
theorem exists_affineMatrix_rep_eq (S : CommAlgCat (CommRingCat.of F))
    {g : Matrix (Fin n) (Fin n) S} (hg : g ∈ K.equations.points S) :
    ∃ x : U.affinePoints S, (K.rep.affineMatrix S x : Matrix (Fin n) (Fin n) S) = g := by
  obtain ⟨χ, rfl⟩ := K.mem_points_iff.1 hg
  refine ⟨AffineCoordinates.algPoint U (CommAlgCat.ofHom χ), ?_⟩
  rw [K.affineMatrix_rep, affinePointHom_algPoint]
  rfl

/-- Reduction of dual-number points reduces their matrices. -/
theorem affineMatrix_rep_reduction (x : Lie.AffinePoints U (DualNumber F)) :
    (K.rep.affineMatrix (CommAlgCat.of (CommRingCat.of F) F) (Lie.reduction U x) :
        Matrix (Fin n) (Fin n) F) =
      (K.rep.affineMatrix (CommAlgCat.of (CommRingCat.of F) (DualNumber F)) x :
        Matrix (Fin n) (Fin n) (DualNumber F)).map TrivSqZeroExt.fst := by
  ext i j
  have h := congrArg (fun g => (Units.val g) i j) (K.rep.affineMatrix_naturality
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom (CommRingCat.of F) F F)) x)
  simp only [Matrix.GeneralLinearGroup.map_apply] at h
  exact h

/-- The matrix of a tangent vector, as a dual-number point, is `1 + ε` times its tangent
matrix. -/
theorem affineMatrix_rep_lieKernel (X : lieKernel U F) :
    (K.rep.affineMatrix (CommAlgCat.of (CommRingCat.of F) (DualNumber F)) X.val :
        Matrix (Fin n) (Fin n) (DualNumber F)) =
      UnitriangularEquations.dualMat 1 (K.rep.tangentMatrix F X) := by
  ext i j
  · have h := congrArg (fun g => g i j) (K.affineMatrix_rep_reduction X.val)
    have hX : Lie.reduction U X.val = 1 := X.property
    simp only [hX, map_one, Units.val_one, Matrix.map_apply] at h
    rw [← h]
    simp [UnitriangularEquations.dualMat]
  · simp only [UnitriangularEquations.dualMat, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add]
    rfl

theorem kernelDifferential_rep_mem_lie (X : Additive (lieKernel U F)) :
    K.rep.kernelDifferential F X ∈ K.equations.lie := by
  rw [UnitriangularEquations.mem_lie_iff, MatrixRepresentation.kernelDifferential_apply,
    ← K.affineMatrix_rep_lieKernel]
  exact K.affineMatrix_rep_mem_points _ _

theorem exists_kernelDifferential_rep_eq {Y : Matrix (Fin n) (Fin n) F}
    (hY : Y ∈ K.equations.lie) : ∃ X, K.rep.kernelDifferential F X = Y := by
  obtain ⟨x, hx⟩ := K.exists_affineMatrix_rep_eq
    (CommAlgCat.of (CommRingCat.of F) (DualNumber F)) (UnitriangularEquations.mem_lie_iff.1 hY)
  have hmem : x ∈ (Lie.reduction U (A := F)).ker := by
    change Lie.reduction U x = 1
    apply K.affineMatrix_rep_injective (CommAlgCat.of (CommRingCat.of F) F)
    apply Units.ext
    rw [K.affineMatrix_rep_reduction, hx, map_one, Units.val_one]
    ext i j
    simp [UnitriangularEquations.dualMat, Matrix.one_apply]
  refine ⟨Additive.ofMul ⟨x, hmem⟩, ?_⟩
  rw [MatrixRepresentation.kernelDifferential_apply]
  have h := K.affineMatrix_rep_lieKernel ⟨x, hmem⟩
  change (K.rep.affineMatrix _ x : Matrix (Fin n) (Fin n) (DualNumber F)) = _ at h
  rw [hx] at h
  ext i j
  have h' := congrArg (fun g => (g i j).snd) h
  simpa [UnitriangularEquations.dualMat] using h'.symm

theorem kernelDifferential_rep_injective : Function.Injective (K.rep.kernelDifferential F) := by
  have := K.mono_rep
  intro X Y h
  exact Lie.targetMapLinear_injective K.rep F
    ((GeneralLinear.DualNumber.pointKernelLinearEquiv (n := Fin n) (R := CommRingCat.of F)
      (A := F)).symm.injective h)

theorem range_kernelDifferential_rep :
    LinearMap.range (K.rep.kernelDifferential F) = K.equations.lie := by
  ext Y
  constructor
  · rintro ⟨X, rfl⟩
    exact K.kernelDifferential_rep_mem_lie X
  · intro hY
    exact K.exists_kernelDifferential_rep_eq hY

/-- The Lie algebra of `U` is the tangent space of the unitriangular equations. -/
def lieEquiv : Additive (lieKernel U F) ≃ₗ[F] K.equations.lie :=
  (LinearEquiv.ofInjective _ K.kernelDifferential_rep_injective).trans
    (LinearEquiv.ofEq _ _ K.range_kernelDifferential_rep)

theorem coe_lieEquiv (X : Additive (lieKernel U F)) :
    (K.lieEquiv X : Matrix (Fin n) (Fin n) F) = K.rep.kernelDifferential F X := rfl

/-- The polynomial endomorphism of the equations induced by an endomorphism of `U`, through
its coordinate pullback. -/
def endo (a : U ⟶ U) : K.equations.PolyEndo :=
  K.polyEndo (AffineHomImageHopfAdapter.pullback a).hom

/-- An endomorphism of `U` acts on matrices of points by its polynomial endomorphism. -/
theorem affineMatrix_rep_comp (a : U ⟶ U) (S : CommAlgCat (CommRingCat.of F))
    (x : U.affinePoints S) :
    (K.rep.affineMatrix S (x ≫ a.hom.hom) : Matrix (Fin n) (Fin n) S) =
      polyMap (K.endo a).P (K.rep.affineMatrix S x : Matrix (Fin n) (Fin n) S) := by
  rw [K.affineMatrix_rep, K.affineMatrix_rep, affinePointHom_comp]
  exact (K.polyMap_polyEndo _ _).symm

/-- On tangent matrices, an endomorphism of `U` acts by the differential of its polynomial
endomorphism. -/
theorem kernelDifferential_rep_targetMapLinear (a : U ⟶ U) (X : Additive (lieKernel U F)) :
    K.rep.kernelDifferential F (Lie.targetMapLinear a F X) =
      (K.endo a).diff (K.rep.kernelDifferential F X) := by
  have h1 := K.affineMatrix_rep_lieKernel (Lie.targetMap a F X.toMul)
  have h2 := K.affineMatrix_rep_comp a (CommAlgCat.of (CommRingCat.of F) (DualNumber F))
    X.toMul.val
  rw [K.affineMatrix_rep_lieKernel] at h2
  have h3 := polyMap_dualMat_one (K.endo a).map_one (R := F) (K.rep.tangentMatrix F X.toMul)
  have e : ∀ M : Matrix (Fin n) (Fin n) F, M.map (algebraMap F F) = M := fun M => by
    ext; rfl
  rw [e, e] at h3
  have h := h1.symm.trans (h2.trans h3)
  ext i j
  have h' := congrArg (fun g => (g i j).snd) h
  simp [UnitriangularEquations.dualMat] at h'
  exact h'

section Rational

variable [TopologicalSpace F] [IsTopologicalRing F]

local instance {r : ℕ} : IsAffine (GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin r) (CommRingCat.of F)

omit [IsTopologicalRing F] in
theorem rationalPointsAffineHomeomorph_comp {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] (f : U ⟶ H) (g : rationalPoints U) :
    H.rationalPointsAffineHomeomorph (g ≫ f.hom.hom) =
      U.rationalPointsAffineHomeomorph g ≫ f.hom.hom := by
  apply Over.OverMorphism.ext
  have h1 := rationalPointsAffineHomeomorph_left (G := H) (g ≫ f.hom.hom)
  have h2 := rationalPointsAffineHomeomorph_left (G := U) g
  rw [Over.comp_left] at h1 ⊢
  exact h1.trans (congrArg (· ≫ f.hom.hom.left) h2.symm)

/-- Rational matrices are matrices of the corresponding points with values in `F`. -/
theorem rationalMatrix_rep (g : rationalPoints U) :
    (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) =
      (K.rep.affineMatrix (CommAlgCat.of (CommRingCat.of F) F)
        (U.rationalPointsAffineHomeomorph g) : Matrix (Fin n) (Fin n) F) := by
  rw [MatrixRepresentation.rationalMatrix_eq_pointHomeomorph,
    GeneralLinear.affinePointsHomeomorph_apply, rationalPointsAffineHomeomorph_comp]
  rfl

theorem rationalMatrix_rep_injective :
    Function.Injective
      (fun g : rationalPoints U => (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F)) := by
  intro g h hgh
  simp only [K.rationalMatrix_rep] at hgh
  let : TopologicalSpace (rationalPoints U) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F U.X
  let := U.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of F) F)
  exact U.rationalPointsAffineHomeomorph.injective
    (K.affineMatrix_rep_injective _ (Units.ext hgh))

theorem rationalMatrix_rep_mem_points (g : rationalPoints U) :
    (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) ∈ K.equations.points F := by
  rw [K.rationalMatrix_rep]
  exact K.affineMatrix_rep_mem_points _ _

theorem exists_rationalMatrix_rep_eq {m : Matrix (Fin n) (Fin n) F}
    (hm : m ∈ K.equations.points F) :
    ∃ g : rationalPoints U, (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) = m := by
  obtain ⟨x, hx⟩ := K.exists_affineMatrix_rep_eq (CommAlgCat.of (CommRingCat.of F) F) hm
  let : TopologicalSpace (rationalPoints U) :=
    Langlands.AlgebraicGeometry.PointTopology.rationalPointTopology F U.X
  let := U.affinePointsTopologicalSpace (CommAlgCat.of (CommRingCat.of F) F)
  refine ⟨U.rationalPointsAffineHomeomorph.symm x, ?_⟩
  rw [K.rationalMatrix_rep, Homeomorph.apply_symm_apply, hx]

theorem rationalMatrix_rep_map (a : U ⟶ U) (g : rationalPoints U) :
    (K.rep.rationalMatrix (rationalPoints.map a g) : Matrix (Fin n) (Fin n) F) =
      polyMap (K.endo a).P (K.rep.rationalMatrix g : Matrix (Fin n) (Fin n) F) := by
  rw [K.rationalMatrix_rep, K.rationalMatrix_rep, ← K.affineMatrix_rep_comp,
    rationalPoints.map_apply, rationalPointsAffineHomeomorph_comp]

end Rational

end UnitriangularCoefficients

end Langlands.GroupScheme.Unipotent
