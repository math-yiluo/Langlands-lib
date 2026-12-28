import Langlands.Endoscopy.LieKernel.SplitMatrixTest
import Langlands.GroupScheme.Lie.AffineBracketMatrix
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.GroupScheme.Reductive.GeneralLinearMaximal
import Langlands.GroupScheme.Lie.ElementCentralizerQuotient
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability

/-! # Matrix coordinates for the rational Lie algebra of `GL₂` -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

universe u

variable {F : Type u} [Field F]

/-- The group scheme `GL₂` over `F`. -/
abbrev G2 (F : Type u) [Field F] := GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)

theorem locallyOfFiniteType_G2 : LocallyOfFiniteType (G2 F).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin 2)).smooth
  inferInstance

attribute [local instance] locallyOfFiniteType_G2

/-- Matrix coordinates on the rational Lie algebra. -/
abbrev coord : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Space (G2 F) :=
  GeneralLinear.DualNumber.pointKernelLinearEquiv (R := CommRingCat.of F) (A := F)

/-- The matrix of a rational point. -/
def mat : rationalPoints (G2 F) ≃* GL (Fin 2) F :=
  (AffineWeil.sectionsCoeffEquiv F (G2 F)).trans
    (GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of (CommRingCat.of F) F))

/-- The adjoint action is matrix conjugation. -/
theorem smul_coord (g : rationalPoints (G2 F)) (X : Matrix (Fin 2) (Fin 2) F) :
    g • coord X = coord ((mat g : Matrix (Fin 2) (Fin 2) F) * X *
      (((mat g)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) :=
  GeneralLinear.DualNumber.adjoint_pointKernelLinearEquiv _ X

theorem smul_coord' (g : rationalPoints (G2 F)) (x : Space (G2 F)) :
    g • x = coord ((mat g : Matrix (Fin 2) (Fin 2) F) * coord.symm x *
      (((mat g)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by
  conv_lhs => rw [← coord.apply_symm_apply x]
  exact smul_coord g _

/-- The trace form in Lie coordinates. -/
def traceForm : LinearMap.BilinForm F (Space (G2 F)) :=
  LinearMap.mk₂ F (fun x y => Matrix.trace (coord.symm x * coord.symm y))
    (fun x x' y => by rw [map_add, Matrix.add_mul, Matrix.trace_add])
    (fun c x y => by rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun x y y' => by rw [map_add, Matrix.mul_add, Matrix.trace_add])
    (fun c x y => by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

@[simp] theorem traceForm_coord (X Y : Matrix (Fin 2) (Fin 2) F) :
    traceForm (coord X) (coord Y) = Matrix.trace (X * Y) := by
  simp [traceForm]

theorem traceForm_apply (x y : Space (G2 F)) :
    traceForm x y = Matrix.trace (coord.symm x * coord.symm y) := rfl

/-- The trace pairing as an invariant nondegenerate form. -/
def tracePairing : Pairing (G2 F) where
  form := traceForm
  symmetric := by
    refine ⟨fun x y => ?_⟩
    simp only [traceForm_apply]
    exact Matrix.trace_mul_comm _ _
  nonsingular := by
    have hleft : LinearMap.SeparatingLeft (traceForm (F := F)) := by
      intro x hx
      apply coord.symm.injective
      rw [LinearEquiv.map_zero]
      ext i j
      have h := hx (coord (Matrix.single j i 1))
      rw [traceForm_apply, LinearEquiv.symm_apply_apply, Matrix.trace_mul_single] at h
      simpa using h
    refine ⟨hleft, fun y hy => hleft y fun x => ?_⟩
    rw [traceForm_apply, Matrix.trace_mul_comm, ← traceForm_apply]
    exact hy x
  invariant := by
    intro g x y
    rw [smul_coord', smul_coord', traceForm_apply, traceForm_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    set M : Matrix (Fin 2) (Fin 2) F := (mat g : Matrix (Fin 2) (Fin 2) F)
    set N : Matrix (Fin 2) (Fin 2) F := (((mat g)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    have hNM : N * M = 1 := by simp [M, N]
    calc Matrix.trace (M * coord.symm x * N * (M * coord.symm y * N))
        = Matrix.trace (M * (coord.symm x * (N * M) * coord.symm y * N)) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((coord.symm x * (N * M) * coord.symm y * N) * M) :=
          Matrix.trace_mul_comm _ _
      _ = Matrix.trace (coord.symm x * coord.symm y) := by
          rw [hNM, Matrix.mul_one, Matrix.mul_assoc, hNM, Matrix.mul_one]

@[simp] theorem tracePairing_form (X Y : Matrix (Fin 2) (Fin 2) F) :
    (tracePairing (F := F)).form (coord X) (coord Y) = Matrix.trace (X * Y) :=
  traceForm_coord X Y

section Discriminant

attribute [local instance 100] LieRing.ofAssociativeRing

theorem lieDiscriminant_coord (X : Matrix (Fin 2) (Fin 2) F) :
    lieDiscriminant F (coord X) = lieDiscriminant F X :=
  LeviDiscriminant.lieDiscriminant_lieEquiv
    (GeneralLinear.DualNumber.pointKernelLieEquiv (n := Fin 2) (R := CommRingCat.of F) (A := F)) X

/-- Diagonal and off-diagonal entries. -/
def blockEquiv : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] (F × F) × (F × F) where
  toFun X := ((X 0 0, X 1 1), (X 0 1, X 1 0))
  invFun p := !![p.1.1, p.2.1; p.2.2, p.1.2]
  map_add' X Y := rfl
  map_smul' c X := rfl
  left_inv X := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv p := rfl

@[simp] theorem blockEquiv_apply (X : Matrix (Fin 2) (Fin 2) F) :
    blockEquiv X = ((X 0 0, X 1 1), (X 0 1, X 1 0)) := rfl

@[simp] theorem blockEquiv_symm_apply (p : (F × F) × (F × F)) :
    blockEquiv.symm p = !![p.1.1, p.2.1; p.2.2, p.1.2] := rfl

theorem detModuloKernel_zero (V : Type*) [AddCommGroup V] [Module F V] :
    detModuloKernel (0 : Module.End F V) = 1 := by
  unfold detModuloKernel
  have : Subsingleton (V ⧸ LinearMap.ker (0 : Module.End F V)) := by
    rw [LinearMap.ker_zero]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  exact LinearMap.det_eq_one_of_subsingleton _

theorem lieDiscriminant_diagonal (a b : F) (hab : a ≠ b) :
    lieDiscriminant F (Matrix.diagonal ![a, b]) = (a - b) * (b - a) := by
  change detModuloKernel (LieAlgebra.ad F _ (Matrix.diagonal ![a, b])) = _
  rw [← LeviDiscriminant.detModuloKernel_conj _ blockEquiv]
  have key : (blockEquiv (F := F)).toLinearMap ∘ₗ
      LieAlgebra.ad F _ (Matrix.diagonal ![a, b]) ∘ₗ (blockEquiv (F := F)).symm.toLinearMap =
      (0 : Module.End F (F × F)).prodMap
        (LinearMap.prodMap ((a - b) • LinearMap.id) ((b - a) • LinearMap.id)) := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩ := p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, blockEquiv_symm_apply,
      LieAlgebra.ad_apply, Ring.lie_def, blockEquiv_apply, LinearMap.prodMap_apply,
      LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      (simp only [Prod.fst_zero, Prod.snd_zero]; ring)
  rw [key, LeviDiscriminant.detModuloKernel_prodMap, detModuloKernel_zero, one_mul,
    LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self, pow_one, pow_one, mul_one, mul_one]
  intro p q hpq
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.mk.injEq,
    smul_eq_mul] at hpq
  exact Prod.ext (mul_left_cancel₀ h1 hpq.1) (mul_left_cancel₀ h2 hpq.2)

end Discriminant

section Commute

open GeneralLinear.DualNumber

/-- Commutation of the constant lift with an infinitesimal point is matrix commutation. -/
theorem commute_constant_iff {A : Type u} [CommRing A] [Algebra F A]
    (p : AffinePoints (Fin 2) (CommRingCat.of F) A) (D : Matrix (Fin 2) (Fin 2) F) :
    Commute (Lie.constant (G2 F) p)
        (lieKernelMap (G2 F) (Algebra.ofId (CommRingCat.of F) A)
          (pointKernelEquiv (R := CommRingCat.of F) D)).val ↔
      Commute (GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F)
          (CommAlgCat.of (CommRingCat.of F) A) p : Matrix (Fin 2) (Fin 2) A)
        (D.map (algebraMap F A)) := by
  set φ := GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F)
    (CommAlgCat.of (CommRingCat.of F) (DualNumber A))
  set M := GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F)
    (CommAlgCat.of (CommRingCat.of F) A) p
  have h1 : φ (Lie.constant (G2 F) p) =
      Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom A A) M :=
    affineMap_matrix (TrivSqZeroExt.inlAlgHom (CommRingCat.of F) A A) p
  have h2 : (lieKernelMap (G2 F) (Algebra.ofId (CommRingCat.of F) A)
      (pointKernelEquiv (R := CommRingCat.of F) D)).val =
      pointUnit (R := CommRingCat.of F) (D.map (Algebra.ofId (CommRingCat.of F) A)) :=
    pointUnit_naturality (Algebra.ofId (CommRingCat.of F) A) D
  have hφ : ∀ x y, Commute x y ↔ Commute (φ x) (φ y) := fun x y =>
    ⟨fun h => h.map φ, fun h => by
      have := h.map φ.symm
      simpa only [MulEquiv.symm_apply_apply] using this⟩
  rw [h2, hφ, h1, pointUnit_matrix, ← Commute.units_val_iff]
  have hmap : ((Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom A A) M : GL (Fin 2) _) :
      Matrix (Fin 2) (Fin 2) (DualNumber A)) =
      (M : Matrix (Fin 2) (Fin 2) A).map (TrivSqZeroExt.inlHom A A) := rfl
  simp only [matrixUnit_val, hmap]
  set D' : Matrix (Fin 2) (Fin 2) A := D.map (Algebra.ofId (CommRingCat.of F) A)
  have hD' : D.map (algebraMap F A) = D' := rfl
  rw [hD']
  constructor
  · intro h
    have h' := h.eq
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      constantMatrix_mul_epsilonMatrix, epsilonMatrix_mul_constantMatrix] at h'
    have h'' := add_left_cancel h'
    refine Commute.eq ?_
    ext i j
    have := congrArg (fun N => TrivSqZeroExt.snd (N i j)) h''
    simpa using this
  · intro h
    refine (Commute.add_right (Commute.one_right _) ?_)
    change _ * _ = _ * _
    rw [constantMatrix_mul_epsilonMatrix, epsilonMatrix_mul_constantMatrix, h.eq]

end Commute

section Diagonal

/-- Commutation with a diagonal matrix with distinct entries forces diagonality. -/
theorem commute_diagonal_iff {A : Type u} [CommRing A] (M : Matrix (Fin 2) (Fin 2) A)
    (a b : A) (hab : IsUnit (a - b)) :
    Commute M (Matrix.diagonal ![a, b]) ↔ M 0 1 = 0 ∧ M 1 0 = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    have h10 := congrFun (congrFun h.eq 1) 0
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01 h10
    constructor
    · have : M 0 1 * (b - a) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (h01.trans (mul_comm _ _))
      have hu : IsUnit (b - a) := by rw [← neg_sub]; exact hab.neg
      exact (hu.mul_left_eq_zero).mp this
    · have : M 1 0 * (a - b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr (h10.trans (mul_comm _ _))
      exact (hab.mul_left_eq_zero).mp this
  · rintro ⟨h01, h10⟩
    refine Commute.eq ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, h01, h10, mul_comm]

theorem isDiagonalGL_iff {A : Type u} [CommRing A] (M : GL (Fin 2) A) :
    GeneralLinear.IsDiagonalGL M ↔
      (M : Matrix (Fin 2) (Fin 2) A) 0 1 = 0 ∧ (M : Matrix (Fin 2) (Fin 2) A) 1 0 = 0 := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 1 0 (by decide)⟩
  · rintro ⟨h01, h10⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

end Diagonal

section Regular

open GeneralLinear.DualNumber

variable {a b : F}

/-- An affine point centralizes the infinitesimal diagonal point exactly when its
matrix is diagonal. -/
theorem commute_constant_diag_iff (hab : a ≠ b) {A : Type u} [CommRing A] [Algebra F A]
    (p : AffinePoints (Fin 2) (CommRingCat.of F) A) :
    Commute (Lie.constant (G2 F) p)
        (lieKernelMap (G2 F) (Algebra.ofId (CommRingCat.of F) A)
          (pointKernelEquiv (R := CommRingCat.of F) (Matrix.diagonal ![a, b]))).val ↔
      GeneralLinear.IsDiagonalGL (GeneralLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F)
          (CommAlgCat.of (CommRingCat.of F) A) p) := by
  rw [commute_constant_iff, isDiagonalGL_iff]
  have hd : (Matrix.diagonal ![a, b]).map (algebraMap F A) =
      Matrix.diagonal ![algebraMap F A a, algebraMap F A b] := by
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hd]
  apply commute_diagonal_iff
  rw [← map_sub]
  exact (Ne.isUnit (sub_ne_zero.mpr hab)).map _

/-- The diagonal torus represents the centralizer of a regular diagonal element. -/
theorem isRepresentedBy_diagonalTorus (hab : a ≠ b) :
    (Lie.elementCentralizer (G2 F) (coord (Matrix.diagonal ![a, b])).toMul).IsRepresentedBy
      (GeneralLinear.diagonalTorus (Fin 2) (CommRingCat.of F)) := by
  have hcl := GeneralLinear.isClosedSubgroup_diagonalTorus (Fin 2) (CommRingCat.of F)
  have : IsClosedImmersion (GeneralLinear.diagonalTorus (Fin 2) (CommRingCat.of F)).hom.hom.left :=
    hcl
  refine ⟨Over.mono_of_mono_left _, ?_⟩
  set X := (coord (F := F) (Matrix.diagonal ![a, b])).toMul with hX
  have hX' : X = pointKernelEquiv (R := CommRingCat.of F) (Matrix.diagonal ![a, b]) := rfl
  apply le_antisymm
  · rw [SubgroupFunctor.le_def]
    intro U g hg
    obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    rw [Lie.mem_elementCentralizer]
    intro A _ _ c
    rw [hX', commute_constant_diag_iff hab,
      GeneralLinear.affinePointsEquiv_eq_map_pointsEquiv, ← Category.assoc]
    exact (GeneralLinear.isDiagonalGL_diagonalTorus (Fin 2) (CommRingCat.of F) (c ≫ s)).map _
  · obtain ⟨C, j, hrep, hj⟩ := Lie.elementCentralizer_isClosedRepresentable (G2 F) X
    obtain ⟨e, he⟩ := Lie.exists_elementCentralizerQuotientIso_of_isClosedSubgroup (G2 F) X j hrep hj
    have hι : GeneralLinear.IsDiagonalGL (GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of F) _
        (Lie.elementCentralizerQuotientι (G2 F) X)) := by
      have hmem := Lie.elementCentralizerQuotientι_mem (G2 F) X
      rw [Lie.mem_elementCentralizer] at hmem
      have h := hmem _ (𝟙 _)
      rw [Category.id_comp, hX', commute_constant_diag_iff hab,
        GeneralLinear.affinePointsEquiv_eq_map_pointsEquiv] at h
      intro i k hik
      have h' := h i k hik
      have hinj := (ConcreteCategory.bijective_of_isIso
        (Corepresented.affineSectionsIso (CommAlgCat.of (CommRingCat.of F)
          (Lie.coordinateAlgebra (G2 F) ⧸ Lie.conjugationIdeal (G2 F) X))).hom).1
      apply hinj
      change _ = (Corepresented.affineSectionsIso _).hom.hom 0
      rw [map_zero]
      exact h'
    rw [SubgroupFunctor.le_def]
    intro U g hg
    rw [← hrep.2, SubgroupFunctor.mem_range] at hg
    obtain ⟨s, rfl⟩ := hg
    have hdiag : GeneralLinear.IsDiagonalGL
        (GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of F) U (s ≫ j.hom.hom)) := by
      rw [← he, ← Category.assoc, GeneralLinear.pointsEquiv_naturality]
      exact hι.map _
    refine SubgroupFunctor.mem_range.mpr
      ⟨(splitTorus.pointsEquiv (ULift.{u} (Fin 2)) U).symm (GeneralLinear.diagUnits hdiag), ?_⟩
    apply (GeneralLinear.pointsEquiv (Fin 2) (CommRingCat.of F) U).injective
    rw [GeneralLinear.pointsEquiv_diagonalTorus, MulEquiv.apply_symm_apply,
      GeneralLinear.diagonalTorusUnits_diagUnits]

/-- The diagonal element with distinct entries is regular semisimple with
centralizer the diagonal torus. -/
theorem regular_diag (hab : a ≠ b) :
    RationalLie.RegularTorus (coord (F := F) (Matrix.diagonal ![a, b])) := by
  refine ⟨?_, _, _, GeneralLinear.isMaximalTorus_diagonalTorus F,
    isRepresentedBy_diagonalTorus hab⟩
  rw [lieDiscriminant_coord, lieDiscriminant_diagonal a b hab]
  exact mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hab.symm)

end Regular

section Torus

variable {a b : F}

theorem commute_iff_conj_eq (M : GL (Fin 2) F) (D : Matrix (Fin 2) (Fin 2) F) :
    (M : Matrix (Fin 2) (Fin 2) F) * D * ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = D ↔
      Commute (M : Matrix (Fin 2) (Fin 2) F) D := by
  have h1 : ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M = 1 := by simp
  have h2 : (M : Matrix (Fin 2) (Fin 2) F) * ((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    simp
  constructor
  · intro h
    change _ * _ = _ * _
    conv_rhs => rw [← h]
    rw [Matrix.mul_assoc _ _ (M : Matrix (Fin 2) (Fin 2) F), h1, Matrix.mul_one]
  · intro h
    rw [h.eq, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The rational centralizer of a regular diagonal element is the diagonal subgroup. -/
theorem mem_torus_diag_iff (hab : a ≠ b) (g : rationalPoints (G2 F)) :
    g ∈ torus (G2 F) (coord (F := F) (Matrix.diagonal ![a, b])) ↔
      (mat g : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (mat g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
  rw [MulAction.mem_stabilizer_iff, smul_coord, coord.injective.eq_iff,
    commute_iff_conj_eq]
  exact commute_diagonal_iff _ a b (Ne.isUnit (sub_ne_zero.mpr hab))

/-- The antidiagonal Weyl element. -/
def weylMatrix : GL (Fin 2) F where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem weylMatrix_inv : (weylMatrix (F := F))⁻¹ = weylMatrix := by
  ext i j; rfl

/-- An invertible `2 × 2` matrix normalizing the diagonal matrices is diagonal or antidiagonal. -/
theorem diag_or_antidiag [CharZero F] (B : GL (Fin 2) F)
    (hB : ∀ t : GL (Fin 2) F, (t : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 →
      (t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (B * t * B⁻¹ : GL (Fin 2) F) 0 1 = 0 ∧ (B * t * B⁻¹ : GL (Fin 2) F) 1 0 = 0) :
    ((B : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 ∧ (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) ∨
      ((B : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 ∧ (B : Matrix (Fin 2) (Fin 2) F) 1 1 = 0) := by
  let t : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, -1] (by
    simp [Matrix.det_fin_two])
  obtain ⟨h01, h10⟩ := hB t (by rfl) (by rfl)
  set S : GL (Fin 2) F := B * t * B⁻¹ with hS
  have hSB : (S : Matrix (Fin 2) (Fin 2) F) * B = B * t := by
    rw [hS]
    simp only [Units.val_mul]
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    simp
  have t00 : (t : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := rfl
  have t01 : (t : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := rfl
  have t10 : (t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := rfl
  have t11 : (t : Matrix (Fin 2) (Fin 2) F) 1 1 = -1 := rfl
  have e := fun i j => congrFun (congrFun hSB i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [t00, t01, t10, t11, h01, h10, zero_mul, add_zero, zero_add, mul_one, mul_zero,
    mul_neg] at e00 e01 e10 e11
  have hdet : (B : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit B) |>.ne_zero
  rw [Matrix.det_fin_two] at hdet
  have two : (2 : F) ≠ 0 := two_ne_zero
  by_cases hB01 : (B : Matrix (Fin 2) (Fin 2) F) 0 1 = 0
  · left
    refine ⟨hB01, ?_⟩
    rw [hB01, zero_mul, sub_zero] at hdet
    have hB11 : (B : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    have hs1 : (S : Matrix (Fin 2) (Fin 2) F) 1 1 = -1 := mul_right_cancel₀ hB11 (by
      rw [e11]; ring)
    rw [hs1] at e10
    have h : (2 : F) * (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by linear_combination -e10
    exact (mul_eq_zero.mp h).resolve_left two
  · right
    have hs0 : (S : Matrix (Fin 2) (Fin 2) F) 0 0 = -1 := mul_right_cancel₀ hB01 (by
      rw [e01]; ring)
    rw [hs0] at e00
    have h00 : (2 : F) * (B : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by linear_combination -e00
    have hB00 := (mul_eq_zero.mp h00).resolve_left two
    refine ⟨hB00, ?_⟩
    rw [hB00, zero_mul, zero_sub, neg_ne_zero] at hdet
    have hB10 : (B : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := right_ne_zero_of_mul hdet
    have hs1 : (S : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := mul_right_cancel₀ hB10 (by
      rw [e10, one_mul])
    rw [hs1] at e11
    have h11 : (2 : F) * (B : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by linear_combination e11
    exact (mul_eq_zero.mp h11).resolve_left two

theorem weylMatrix_conj (M : GL (Fin 2) F) :
    ((weylMatrix * M * weylMatrix⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
        (M : Matrix (Fin 2) (Fin 2) F) 1 0 ∧
      ((weylMatrix * M * weylMatrix⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
        (M : Matrix (Fin 2) (Fin 2) F) 0 1 := by
  rw [weylMatrix_inv]
  simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem mul_weylMatrix_apply (M : GL (Fin 2) F) :
    ((M * weylMatrix : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
        (M : Matrix (Fin 2) (Fin 2) F) 0 0 ∧
      ((M * weylMatrix : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
        (M : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The rational Weyl group of a split regular diagonal element has order two. -/
theorem weylOrder_diag [CharZero F] (hab : a ≠ b) :
    weylOrder (G2 F) (coord (F := F) (Matrix.diagonal ![a, b])) = 2 := by
  set x := coord (F := F) (Matrix.diagonal ![a, b])
  set T := torus (G2 F) x
  set N := Subgroup.normalizer (T : Set (rationalPoints (G2 F)))
  have hmem := mem_torus_diag_iff (F := F) hab
  unfold weylOrder
  change Nat.card (Quotient (QuotientGroup.rightRel (T.subgroupOf N))) = 2
  rw [Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)]
  change (T.subgroupOf N).index = 2
  set w : rationalPoints (G2 F) := mat.symm weylMatrix
  have hw : w ∈ N := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [hmem, hmem, map_mul, map_mul, map_inv,
      MulEquiv.apply_symm_apply, (weylMatrix_conj (mat h)).1, (weylMatrix_conj (mat h)).2]
    exact and_comm
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨w, hw⟩, fun b' => ?_⟩
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, hmem, hmem, map_mul,
    MulEquiv.apply_symm_apply, (mul_weylMatrix_apply _).1, (mul_weylMatrix_apply _).2]
  have hB : ∀ t : GL (Fin 2) F, (t : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 →
      (t : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (mat (b' : rationalPoints (G2 F)) * t * (mat (b' : rationalPoints (G2 F)))⁻¹ :
        GL (Fin 2) F) 0 1 = 0 ∧
      (mat (b' : rationalPoints (G2 F)) * t * (mat (b' : rationalPoints (G2 F)))⁻¹ :
        GL (Fin 2) F) 1 0 = 0 := by
    intro t h01 h10
    have ht : mat.symm t ∈ T := by
      rw [hmem, MulEquiv.apply_symm_apply]; exact ⟨h01, h10⟩
    have := (Subgroup.mem_normalizer_iff.mp b'.2 (mat.symm t)).mp ht
    rw [hmem, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply] at this
    exact this
  have hdet : (mat (b' : rationalPoints (G2 F)) : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _) |>.ne_zero
  rw [Matrix.det_fin_two] at hdet
  rcases diag_or_antidiag _ hB with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · refine Or.inr ⟨⟨h01, h10⟩, fun ⟨h00, h11⟩ => hdet ?_⟩
    rw [h00, h01, zero_mul, zero_mul, sub_zero]
  · refine Or.inl ⟨⟨h00, h11⟩, fun ⟨h01, h10⟩ => hdet ?_⟩
    rw [h00, h01, zero_mul, zero_mul, sub_zero]

end Torus

section Factor

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The half discriminant of a split regular diagonal element. -/
theorem lieDiscriminantFactor_diag (a b : F) (hab : a ≠ b) :
    lieDiscriminantFactor F (coord (F := F) (Matrix.diagonal ![a, b])) =
      LocalField.residueNormalizedAbsoluteValue F (a - b) := by
  unfold lieDiscriminantFactor
  rw [lieDiscriminant_coord, lieDiscriminant_diagonal a b hab, map_mul,
    AbsoluteValue.map_sub (LocalField.residueNormalizedAbsoluteValue F) b a]
  exact Real.sqrt_mul_self ((LocalField.residueNormalizedAbsoluteValue F).nonneg _)

end Factor

end Langlands.Endoscopy.LieKernel.SplitMatrix
