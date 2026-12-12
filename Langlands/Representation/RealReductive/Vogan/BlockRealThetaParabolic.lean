import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Algebra.MatrixSplitDefect
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof
import Langlands.Representation.RealReductive.Vogan.BlockRealCompactGrading
import Langlands.Representation.RealReductive.Vogan.CompactGeneratorCentralizer

/-! # The real block θ-stable parabolic -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.GroupScheme.GeneralLinear
open scoped TensorProduct
open private compactAdjointEigenspace from Langlands.Representation.RealReductive.Vogan.ThetaParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "R" => glReal n
local notation "MatR" => Matrix (Fin n) (Fin n) ℝ
local notation "MatC" => Matrix (Fin n) (Fin n) ℂ

private theorem glReal_mem_lieAlgebra (X : MatR) : X ∈ (R).lieAlgebra := by
  rw [(generalLinearStructure n).1.2.2.2]
  exact LieSubalgebra.mem_top X

private def glRealLieMatrix : (R).lieAlgebra ≃ₗ⁅ℝ⁆ MatR :=
  LieEquiv.ofBijective (R).lieAlgebra.incl
    ⟨Subtype.val_injective, fun X => ⟨⟨X, glReal_mem_lieAlgebra X⟩, rfl⟩⟩

private abbrev scalarMatrixChart : (ℂ ⊗[ℝ] MatR) ≃ₐ[ℂ] MatC :=
  Langlands.CentralSimple.matrixBaseChangeChart

private def scalarLieMatrix : (ℂ ⊗[ℝ] MatR) ≃ₗ⁅ℂ⁆ MatC :=
  { scalarMatrixChart.toLinearEquiv with
    map_lie' := by
      intro X Y
      change scalarMatrixChart ⁅X, Y⁆ = ⁅scalarMatrixChart X, scalarMatrixChart Y⁆
      induction X using TensorProduct.inductionOn generalizing Y with
      | add X X' hX hX' => simp only [add_lie, map_add, hX, hX']
      | tmul z X =>
        induction Y using TensorProduct.inductionOn with
        | add Y Y' hY hY' =>
          rw [LieRing.lie_add, map_add, hY, hY', map_add, LieRing.lie_add]
        | tmul w Y =>
          have h : ⁅z ⊗ₜ[ℝ] X, w ⊗ₜ[ℝ] Y⁆ =
              (z ⊗ₜ[ℝ] X) * (w ⊗ₜ[ℝ] Y) - (w ⊗ₜ[ℝ] Y) * (z ⊗ₜ[ℝ] X) := by
            rw [LieAlgebra.ExtendScalars.bracket_tmul,
              LieRing.of_associative_ring_bracket, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, mul_comm w z, ← TensorProduct.tmul_sub]
          rw [h, map_sub, map_mul, map_mul, LieRing.of_associative_ring_bracket] }

private def glRealComplexMatrix : (R).complexLieAlgebra ≃ₗ⁅ℂ⁆ MatC :=
  (Langlands.Algebra.LieEnvelopingEquiv.complex glRealLieMatrix).trans scalarLieMatrix

private theorem glRealComplexMatrix_tmul (z : ℂ) (X : (R).lieAlgebra) :
    glRealComplexMatrix (z ⊗ₜ[ℝ] X) = z • (X : MatR).map Complex.ofReal := by
  rw [glRealComplexMatrix, LieEquiv.trans_apply, Langlands.Algebra.LieEnvelopingEquiv.complex_tmul]
  exact Langlands.CentralSimple.matrixBaseChangeChart_tmul z _

private def matrixConjugation (g : MatCˣ) : MatC ≃ₐ[ℂ] MatC where
  toFun X := (g : MatC) * X * (↑(g⁻¹) : MatC)
  invFun X := (↑(g⁻¹) : MatC) * X * (g : MatC)
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by simp [mul_assoc]
  map_add' X Y := by simp [mul_add, add_mul]
  commutes' c := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- The complexified Lie algebra in the paired basis of the real block parabolic. -/
def glRealPairedLieMatrix (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    (R).complexLieAlgebra ≃ₗ⁅ℂ⁆ MatC :=
  glRealComplexMatrix.trans (matrixConjugation (blockPairedBasisUnit σ hσ)⁻¹).toLieEquiv

variable (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)

local notation "B" => blockPairedBasisUnit σ hσ
local notation "E" => glRealPairedLieMatrix σ hσ

theorem glRealPairedLieMatrix_tmul (z : ℂ) (X : (R).lieAlgebra) :
    E (z ⊗ₜ[ℝ] X) = (↑(B⁻¹) : MatC) * (z • (X : MatR).map Complex.ofReal) * (B : MatC) := by
  simp only [glRealPairedLieMatrix, LieEquiv.trans_apply, glRealComplexMatrix_tmul, AlgEquiv.toLieEquiv_apply]
  change _ * _ * (↑((B⁻¹)⁻¹) : MatC) = _
  rw [inv_inv]

private def complexScalarMatrix : MatR →+* MatC where
  toFun X := X.map Complex.ofReal
  map_zero' := by ext i j; simp
  map_one' := by ext i j; simp [Matrix.one_apply]; split <;> simp
  map_add' X Y := by ext i j; simp
  map_mul' X Y := Matrix.map_mul (f := algebraMap ℝ ℂ)

/-- The unit of the paired basis obtained from a real invertible matrix. -/
def glRealPairedMatrixUnit (g : Langlands.GeneralLinear n ℝ) : MatCˣ :=
  B⁻¹ * Units.map complexScalarMatrix.toMonoidHom g * B

theorem glRealPairedMatrixUnit_val (g : Langlands.GeneralLinear n ℝ) :
    (glRealPairedMatrixUnit σ hσ g : MatC) =
      (↑(B⁻¹) : MatC) * (g : MatR).map Complex.ofReal * (B : MatC) :=
  rfl

theorem glRealPairedMatrixUnit_inv (g : Langlands.GeneralLinear n ℝ) :
    glRealPairedMatrixUnit σ hσ g⁻¹ = (glRealPairedMatrixUnit σ hσ g)⁻¹ := by
  simp [glRealPairedMatrixUnit, mul_assoc]

theorem glRealPairedLieMatrix_adjoint (g : Langlands.GeneralLinear n ℝ) (X : (R).complexLieAlgebra) :
    E ((R).complexAdjoint g X) = (glRealPairedMatrixUnit σ hσ g : MatC) * E X *
      (↑((glRealPairedMatrixUnit σ hσ g)⁻¹) : MatC) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp [hX, hY, mul_add, add_mul]
  | tmul z X =>
    rw [(R).complexAdjoint_tmul, glRealPairedLieMatrix_tmul, glRealPairedLieMatrix_tmul,
      ← glRealPairedMatrixUnit_inv, glRealPairedMatrixUnit_val, glRealPairedMatrixUnit_val,
      (R).coe_adjoint_apply, glReal.toUnits_apply]
    rw [show ((g : MatR) * (X : MatR) * (↑(g⁻¹) : MatR)).map Complex.ofReal =
        (g : MatR).map Complex.ofReal * (X : MatR).map Complex.ofReal *
          (↑(g⁻¹) : MatR).map Complex.ofReal from complexScalarMatrix.map_mul _ _ |>.trans
            (congrArg (fun M => M * ((↑(g⁻¹) : MatR).map Complex.ofReal)) (complexScalarMatrix.map_mul _ _))]
    simp [mul_assoc]

theorem glRealPairedLieMatrix_cartan (X : (R).complexLieAlgebra) :
    E (((R).lieCartan.baseChange ℂ) X) = blockReversalCartan σ (E X) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    simp only [map_add]
    rw [hX, hY]
    ext i j
    simp only [Matrix.add_apply, blockReversalCartan, Matrix.of_apply, neg_add]
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, glRealPairedLieMatrix_tmul,
      glRealPairedLieMatrix_tmul, blockPairedCartan hσ]
    rw [(R).coe_lieCartan, glReal.dagger_apply, Matrix.map_neg _ Complex.ofReal_neg,
      Matrix.transpose_map, Matrix.transpose_smul, smul_neg, Matrix.mul_neg, Matrix.neg_mul]

private def blockRealUpperLie (e : Fin n → ℤ) : LieSubalgebra ℂ (R).complexLieAlgebra :=
  (lieSubalgebraOfSubalgebra ℂ MatC
    (Matrix.blockTriangularSubalgebra ℂ ℂ (OrderDual.toDual ∘ e))).comap (E).toLieHom

private theorem blockRealUpperLie_theta (e : Fin n → ℤ) (he : ∀ i, e (σ i) = -e i) :
    (blockRealUpperLie σ hσ e).toSubmodule.map ((R).lieCartan.baseChange ℂ) =
      (blockRealUpperLie σ hσ e).toSubmodule := by
  have hPres (X : (R).complexLieAlgebra) (hX : X ∈ blockRealUpperLie σ hσ e) :
      ((R).lieCartan.baseChange ℂ) X ∈ blockRealUpperLie σ hσ e := by
    change (E (((R).lieCartan.baseChange ℂ) X)).BlockTriangular _
    rw [glRealPairedLieMatrix_cartan]
    exact blockReversalCartan_preserves_blockTriangular e σ
      (fun i j hij => by rw [he i, he j]; exact neg_lt_neg hij) hX
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact hPres X hX
  · intro X hX
    refine ⟨((R).lieCartan.baseChange ℂ) X, hPres X hX, ?_⟩
    apply (E).injective
    change E ((R).lieCartan.baseChange ℂ ((R).lieCartan.baseChange ℂ X)) = E X
    rw [glRealPairedLieMatrix_cartan, glRealPairedLieMatrix_cartan]
    ext i j
    simp [blockReversalCartan, hσ i, hσ j]

private theorem blockReal_mem_normalizer (e : Fin n → ℤ) (he : ∀ i, e (σ i) = -e i)
    (g : Langlands.GeneralLinear n ℝ) :
    g ∈ (R).complexLieNormalizer (blockRealUpperLie σ hσ e) ↔
      glRealPairedMatrixUnit σ hσ g ∈ blockLeviSubgroup ℂ e := by
  let u := glRealPairedMatrixUnit σ hσ g
  have hu : IsRealUnderBlockReversal σ (u : MatC) :=
    (blockPairedRealCoordinates (Fin n) σ hσ u).mpr ⟨g, rfl⟩
  have hNorm := blockRealParabolicNormalizer (Fin n) e σ
    (fun i j hij => by rw [he j, he i]; exact neg_lt_neg hij) u hu
  constructor
  · intro hg
    apply hNorm.mp
    intro M hM
    have hg' := ((R).complexLieNormalizer (blockRealUpperLie σ hσ e)).inv_mem hg
    have hX : (E).symm M ∈ blockRealUpperLie σ hσ e := by
      change (E ((E).symm M)).BlockTriangular _
      rwa [LieEquiv.apply_symm_apply]
    have h := (hg' ((E).symm M)).mpr hX
    change (E ((R).complexAdjoint g⁻¹ ((E).symm M))).BlockTriangular _ at h
    rwa [glRealPairedLieMatrix_adjoint, LieEquiv.apply_symm_apply, glRealPairedMatrixUnit_inv,
      inv_inv] at h
  · intro hg X
    have hg' := (blockLeviSubgroup ℂ e).inv_mem hg
    change (E ((R).complexAdjoint g X)).BlockTriangular _ ↔ (E X).BlockTriangular _
    rw [glRealPairedLieMatrix_adjoint]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := hNorm.mpr hg _ h
      change ((↑(u⁻¹) : MatC) * ((u : MatC) * E X * (↑(u⁻¹) : MatC)) * (u : MatC)).BlockTriangular _ at h'
      rwa [← mul_assoc (↑(u⁻¹) : MatC) ((u : MatC) * E X), ← mul_assoc (↑(u⁻¹) : MatC),
        Units.inv_mul, one_mul, mul_assoc (E X), Units.inv_mul, mul_one] at h'
    · have hu' : IsRealUnderBlockReversal σ (↑(u⁻¹) : MatC) := by
        rw [show u⁻¹ = glRealPairedMatrixUnit σ hσ g⁻¹ from (glRealPairedMatrixUnit_inv σ hσ g).symm]
        exact (blockPairedRealCoordinates (Fin n) σ hσ _).mpr ⟨↑(g⁻¹), rfl⟩
      simpa only [u, inv_inv] using
        (blockRealParabolicNormalizer (Fin n) e σ
          (fun i j hij => by rw [he j, he i]; exact neg_lt_neg hij) u⁻¹ hu').mpr hg' (E X) h

private theorem blockReal_levi_mem_iff_commute (e : Fin n → ℤ) (u : MatCˣ) :
    u ∈ blockLeviSubgroup ℂ e ↔ Commute (u : MatC) (Matrix.diagonal (fun i => (e i : ℂ))) := by
  rw [mem_blockLeviSubgroup]
  constructor
  · intro hu
    apply Matrix.ext
    intro i j
    change ((u : MatC) * Matrix.diagonal (fun i => (e i : ℂ))) i j =
      (Matrix.diagonal (fun i => (e i : ℂ)) * (u : MatC)) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : e i = e j
    · rw [h, mul_comm]
    · rw [hu i j h, zero_mul, mul_zero]
  · intro h i j hij
    have hEntry := congrArg (fun M : MatC => M i j) h.eq
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (e i : ℂ)] at hEntry
    have hz : (u : MatC) i j * ((e j : ℂ) - (e i : ℂ)) = 0 := by
      rw [mul_sub, hEntry, sub_self]
    exact (mul_eq_zero.mp hz).resolve_right (by
      intro hz
      exact hij (Int.cast_injective (sub_eq_zero.mp hz).symm))

private theorem blockReal_normalizer_eq_centralizer (e : Fin n → ℤ)
    (he : ∀ i, e (σ i) = -e i) (Z : (R).realKAlgebra)
    (hZ : E (Complex.I ⊗ₜ[ℝ] (Z : (R).lieAlgebra)) = Matrix.diagonal (fun i => (e i : ℂ))) :
    (R).complexLieNormalizer (blockRealUpperLie σ hσ e) = (R).compactGeneratorCentralizer Z := by
  let f : MatR →+* MatC := (matrixConjugation B⁻¹).toRingHom.comp complexScalarMatrix
  have hf (X : MatR) : f X = (↑(B⁻¹) : MatC) * X.map Complex.ofReal * (B : MatC) := by
    change _ * X.map Complex.ofReal * (↑((B⁻¹)⁻¹) : MatC) = _
    rw [inv_inv]
  have hfInj : Function.Injective f := by
    intro X Y h
    have h' := (matrixConjugation B⁻¹).injective h
    ext i j
    exact Complex.ofReal_injective (congrArg (fun M : MatC => M i j) h')
  have hD : Matrix.diagonal (fun i => (e i : ℂ)) = Complex.I • f (Z : (R).lieAlgebra) := by
    rw [← hZ, glRealPairedLieMatrix_tmul, hf, Matrix.mul_smul, smul_mul_assoc]
  ext g
  rw [blockReal_mem_normalizer σ hσ e he, blockReal_levi_mem_iff_commute,
    (R).mem_compactGeneratorCentralizer, hD, Commute.smul_right_iff₀ Complex.I_ne_zero]
  change Commute (f (g : MatR)) (f (Z : (R).lieAlgebra)) ↔
    Commute (g : MatR) ((Z : (R).lieAlgebra) : MatR)
  exact ⟨fun h => hfInj (by simpa only [map_mul] using h.eq), fun h => h.map f⟩

private theorem blockReal_mem_adjointEigenspace (e : Fin n → ℤ) (Z : (R).realKAlgebra)
    (hZ : E (Complex.I ⊗ₜ[ℝ] (Z : (R).lieAlgebra)) = Matrix.diagonal (fun i => (e i : ℂ)))
    (c : ℝ) (X : (R).complexLieAlgebra) :
    X ∈ compactAdjointEigenspace R Z c ↔ E X ∈ blockGradeEigenspace e c := by
  change (⁅Complex.I ⊗ₜ[ℝ] (Z : (R).lieAlgebra), X⁆ - (c : ℂ) • X = 0) ↔
    (⁅Matrix.diagonal (fun i => (e i : ℂ)), E X⁆ - (c : ℂ) • E X = 0)
  constructor
  · intro h
    have h' := congrArg (glRealPairedLieMatrix σ hσ) h
    simpa only [map_sub, LieEquiv.map_lie, map_smul, map_zero, hZ] using h'
  · intro h
    apply (E).injective
    simpa only [LieEquiv.coe_toLieHom, map_sub, LieEquiv.map_lie, map_smul, map_zero, hZ] using h

private theorem blockReal_centralizer_range (Z : (R).realKAlgebra) :
    LinearMap.range ((R).compactGeneratorCentralizerSubgroup Z).complexInclusion.toLinearMap =
      compactAdjointEigenspace R Z 0 := by
  rw [compactGeneratorCentralizer MatR (Langlands.GeneralLinear n ℝ) R Z]
  ext X
  change (⁅(1 : ℂ) ⊗ₜ[ℝ] (Z : (R).lieAlgebra), X⁆ = 0) ↔
    (⁅Complex.I ⊗ₜ[ℝ] (Z : (R).lieAlgebra), X⁆ - ((0 : ℝ) : ℂ) • X = 0)
  let Y : (R).complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : (R).lieAlgebra)
  have hY : (Complex.I ⊗ₜ[ℝ] (Z : (R).lieAlgebra)) = Complex.I • Y := by
    change _ = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (Z : (R).lieAlgebra))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [Complex.ofReal_zero, zero_smul, sub_zero, hY, smul_lie Complex.I Y X,
    smul_eq_zero_iff_right Complex.I_ne_zero]

private theorem blockDiagonalPart_idem (e : Fin n → ℤ) (M : MatC) :
    blockDiagonalPart ℂ e (blockDiagonalPart ℂ e M) = blockDiagonalPart ℂ e M := by
  ext i j
  simp only [blockDiagonalPart_apply]
  split <;> simp

private theorem blockDiagonalPart_fix_unit (e : Fin n → ℤ) {u : MatCˣ}
    (hu : u ∈ blockLeviSubgroup ℂ e) :
    blockDiagonalPart ℂ e (u : MatC) = (u : MatC) := by
  ext i j
  rw [blockDiagonalPart_apply]
  split_ifs with h
  · rfl
  · exact ((mem_blockLeviSubgroup ℂ e).mp hu i j h).symm

private def blockRealProjectionMatrix (e : Fin n → ℤ) :
    blockRealUpperLie σ hσ e →ₗ⁅ℂ⁆ MatC where
  toFun X := blockDiagonalPart ℂ e (E X)
  map_add' X Y := by
    change blockDiagonalPart ℂ e (E ((X : (R).complexLieAlgebra) + Y)) = _
    rw [map_add]
    ext i j
    simp only [blockDiagonalPart_apply, Matrix.add_apply]
    split <;> simp
  map_smul' c X := by
    change blockDiagonalPart ℂ e (E (c • (X : (R).complexLieAlgebra))) = _
    rw [map_smul]
    ext i j
    simp only [blockDiagonalPart_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp
  map_lie' {X Y} := by
    change blockDiagonalPart ℂ e (E ⁅(X : (R).complexLieAlgebra), (Y : (R).complexLieAlgebra)⁆) = _
    rw [LieEquiv.map_lie]
    change blockDiagonalPart ℂ e (E X * E Y - E Y * E X) =
      blockDiagonalPart ℂ e (E X) * blockDiagonalPart ℂ e (E Y) -
        blockDiagonalPart ℂ e (E Y) * blockDiagonalPart ℂ e (E X)
    have hX : (E X).BlockTriangular (OrderDual.toDual ∘ e) := X.property
    have hY : (E Y).BlockTriangular (OrderDual.toDual ∘ e) := Y.property
    rw [← blockDiagonalPart_mul ℂ e hX hY, ← blockDiagonalPart_mul ℂ e hY hX]
    ext i j
    simp only [blockDiagonalPart_apply, Matrix.sub_apply]
    split <;> simp

/-- The upper block Lie algebra in the paired coordinates gives a θ-stable
parabolic, with the block diagonal as its Levi projection. -/
def BlockRealThetaParabolicStatement : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) (e : Fin n → ℤ),
    (∀ i, e (σ i) = -e i) →
    ∃ Q : VoganThetaParabolic (glReal n),
      (∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e)) ∧
      ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
        blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X)

set_option maxHeartbeats 3500000 in
private theorem exists_blockRealThetaParabolic (e : Fin n → ℤ) (he : ∀ i, e (σ i) = -e i) :
    ∃ Q : VoganThetaParabolic R,
      (∀ X, X ∈ Q.lie ↔ (E X).BlockTriangular (OrderDual.toDual ∘ e)) ∧
      ∀ X : Q.lie, E (Q.levi.complexInclusion (Q.projection X)) =
        blockDiagonalPart ℂ e (E X) := by
  let q := blockRealUpperLie σ hσ e
  obtain ⟨Z₀, hSkew, hDiag⟩ := blockRealCompactGrading (Fin n) σ hσ e he
  let Zr : (R).lieAlgebra := ⟨Z₀, glReal_mem_lieAlgebra Z₀⟩
  let Z : (R).realKAlgebra := ⟨Zr, ((R).mem_realKAlgebra).mpr (by
    simpa only [glReal.dagger_apply] using hSkew)⟩
  have hZ : E (Complex.I ⊗ₜ[ℝ] (Z : (R).lieAlgebra)) = Matrix.diagonal (fun i => (e i : ℂ)) := by
    rw [glRealPairedLieMatrix_tmul]
    exact hDiag
  have hNormal : (R).complexLieNormalizer q = (R).compactGeneratorCentralizer Z :=
    blockReal_normalizer_eq_centralizer σ hσ e he Z hZ
  obtain ⟨L, hRange⟩ : ∃ L : RealReductiveSubgroup R ((R).complexLieNormalizer q),
      LinearMap.range L.complexInclusion.toLinearMap = compactAdjointEigenspace R Z 0 := by
    rw [hNormal]
    exact ⟨(R).compactGeneratorCentralizerSubgroup Z, blockReal_centralizer_range Z⟩
  have hRangeChart (X : (R).complexLieAlgebra) :
      X ∈ L.complexInclusion.range ↔ blockDiagonalPart ℂ e (E X) = E X := by
    change X ∈ LinearMap.range L.complexInclusion.toLinearMap ↔ _
    rw [hRange, blockReal_mem_adjointEigenspace σ hσ e Z hZ, mem_zero_blockGradeEigenspace_iff]
  have hLeviLie (Y : L.group.complexLieAlgebra) : L.complexInclusion Y ∈ q := by
    have h := (hRangeChart _).mp (L.complexInclusion.mem_range_self Y)
    intro i j hij
    change e i < e j at hij
    have hEntry := congrArg (fun M : MatC => M i j) h
    rw [blockDiagonalPart_apply, ite_eq_right (ne_of_lt hij)] at hEntry
    exact hEntry.symm
  let M := blockRealProjectionMatrix σ hσ e
  have hProjectionRange (X : q) : (E).symm (M X) ∈ L.complexInclusion.range := by
    apply (hRangeChart _).mpr
    rw [LieEquiv.apply_symm_apply]
    exact blockDiagonalPart_idem e (E X)
  let P₀ : q →ₗ⁅ℂ⁆ L.complexInclusion.range :=
    { toLinearMap := ((E).symm.toLinearEquiv.toLinearMap.comp M.toLinearMap).codRestrict
        L.complexInclusion.range.toSubmodule hProjectionRange
      map_lie' := fun {X Y} => Subtype.ext (by
        change (E).symm (M ⁅X, Y⁆) = ⁅(E).symm (M X), (E).symm (M Y)⁆
        rw [LieHom.map_lie, LieEquiv.map_lie]) }
  have hInj : Function.Injective L.complexInclusion :=
    Module.Flat.lTensor_preserves_injective_linearMap L.lieInclusion.toLinearMap
      (fun X Y h => Subtype.ext (congrArg (fun W : (R).lieAlgebra => (W : MatR)) h))
  let U := LieEquiv.ofInjective L.complexInclusion hInj
  let P := U.symm.toLieHom.comp P₀
  have hP (X : q) : L.complexInclusion (P X) = (E).symm (M X) :=
    congrArg Subtype.val (U.apply_symm_apply (P₀ X))
  have hPChart (X : q) : E (L.complexInclusion (P X)) = blockDiagonalPart ℂ e (E X) := by
    rw [hP, LieEquiv.apply_symm_apply]
    rfl
  have hPLevi (Y : L.group.complexLieAlgebra) : P ⟨L.complexInclusion Y, hLeviLie Y⟩ = Y := by
    apply hInj
    apply (E).injective
    change E (L.complexInclusion (P ⟨L.complexInclusion Y, hLeviLie Y⟩)) = E (L.complexInclusion Y)
    rw [hPChart]
    exact (hRangeChart _).mp (L.complexInclusion.mem_range_self Y)
  have hPAd (k : L.group.maximalCompact) (X : q) :
      P ⟨(R).complexAdjoint (k : (R).complexLieNormalizer q) X,
        (k.1.2 (X : (R).complexLieAlgebra)).mpr X.2⟩ = L.group.pairAdjoint k (P X) := by
    apply hInj
    apply (E).injective
    change E (L.complexInclusion (P _)) = E (L.complexInclusion (L.group.pairAdjoint k (P X)))
    rw [hPChart, L.map_pairAdjoint, VoganThetaParabolic.pairAdjoint_eq_complexAdjoint]
    let g : Langlands.GeneralLinear n ℝ := ((k : (R).complexLieNormalizer q) : Langlands.GeneralLinear n ℝ)
    let u := glRealPairedMatrixUnit σ hσ g
    change blockDiagonalPart ℂ e (E ((R).complexAdjoint g X)) =
      E ((R).complexAdjoint g (L.complexInclusion (P X)))
    rw [glRealPairedLieMatrix_adjoint σ hσ g (L.complexInclusion (P X)), hPChart]
    have hu := (blockReal_mem_normalizer σ hσ e he g).mp k.1.2
    have hui := (blockLeviSubgroup ℂ e).inv_mem hu
    have hUpper (v : MatCˣ) (hv : v ∈ blockLeviSubgroup ℂ e) :
        (v : MatC).BlockTriangular (OrderDual.toDual ∘ e) :=
      fun i j h => (mem_blockLeviSubgroup ℂ e).mp hv i j (ne_of_lt h)
    change blockDiagonalPart ℂ e (E ((R).complexAdjoint g X)) =
      (u : MatC) * blockDiagonalPart ℂ e (E X) * (↑(u⁻¹) : MatC)
    rw [glRealPairedLieMatrix_adjoint]
    change blockDiagonalPart ℂ e ((u : MatC) * E X * (↑(u⁻¹) : MatC)) = _
    have hX : (E X).BlockTriangular (OrderDual.toDual ∘ e) := X.property
    rw [blockDiagonalPart_mul ℂ e ((hUpper u hu).mul hX) (hUpper u⁻¹ hui),
      blockDiagonalPart_mul ℂ e (hUpper u hu) hX,
      blockDiagonalPart_fix_unit e hu, blockDiagonalPart_fix_unit e hui]
  let F : (R).complexLieAlgebra →ₗ[ℂ] MatC := (E).toLinearEquiv.toLinearMap
  have hEigenspace (c : ℝ) :
      compactAdjointEigenspace R Z c = (blockGradeEigenspace e c).comap F :=
    Submodule.ext fun X => blockReal_mem_adjointEigenspace σ hσ e Z hZ c X
  have hSum (ι : Type) (c : ι → ℝ) :
      (⨆ i, compactAdjointEigenspace R Z (c i)) = (⨆ i, blockGradeEigenspace e (c i)).comap F := by
    have hf : Function.Surjective F := (E).surjective
    apply Submodule.map_injective_of_injective (f := F) (E).injective
    rw [Submodule.map_comap_eq_of_surjective hf, Submodule.map_iSup]
    apply iSup_congr
    intro i
    rw [hEigenspace, Submodule.map_comap_eq_of_surjective hf]
  have hTop : (⨆ c : ℝ, compactAdjointEigenspace R Z c) = ⊤ := by
    rw [hSum ℝ (fun c => c), iSup_blockGradeEigenspace_eq_top, Submodule.comap_top]
  have hNil :
      (LinearMap.ker P.toLinearMap).map q.toSubmodule.subtype =
        ⨆ c : Set.Ioi (0 : ℝ), compactAdjointEigenspace R Z c.1 := by
    rw [hSum (Set.Ioi (0 : ℝ)) Subtype.val]
    ext X
    simp only [Submodule.mem_comap, F, LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv,
      mem_iSup_positive_blockGradeEigenspace]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨Y.property, ?_⟩
      change P Y = 0 at hY
      change blockDiagonalPart ℂ e (E (Y : (R).complexLieAlgebra)) = 0
      rw [← hPChart, hY, map_zero, map_zero]
    · rintro ⟨hX, hZero⟩
      refine ⟨⟨X, hX⟩, ?_, rfl⟩
      change P ⟨X, hX⟩ = 0
      apply hInj
      apply (E).injective
      change E (L.complexInclusion (P ⟨X, hX⟩)) = E (L.complexInclusion 0)
      rw [hPChart, map_zero, map_zero]
      exact hZero
  let Q : VoganThetaParabolic R :=
    { lie := q
      thetaStable := blockRealUpperLie_theta σ hσ e he
      levi := L
      leviInLie := hLeviLie
      projection := P
      projectionOnLevi := hPLevi
      projectionAd := hPAd
      compactGrading := ⟨Z, hTop, hRange, hNil⟩ }
  exact ⟨Q, fun _ => Iff.rfl, hPChart⟩

theorem blockRealThetaParabolic : BlockRealThetaParabolicStatement :=
  fun _ σ hσ e he => exists_blockRealThetaParabolic σ hσ e he

#check BlockRealThetaParabolicStatement

end Langlands.RealReductive
