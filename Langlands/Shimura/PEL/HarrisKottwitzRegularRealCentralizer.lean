import Langlands.GroupScheme.AffinePointIso
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.MatrixRepresentation.TorusCharacterDiagonalization
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SplitTorusRationalDetection
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.SplitPartCharacters
import Langlands.Representation.Plancherel.RationalMatrixNormComparison
import Langlands.Representation.Plancherel.TorusNormKernel.NormCharacter
import Langlands.Shimura.PEL.HarrisKottwitzTriples
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCovolumeFactorization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalRegularity
import Langlands.Shimura.Unitary.ClozelMultiplierNormOnPoints
import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Langlands.Shimura.Unitary.ComplexGroupSplitting
import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Mathlib.RingTheory.Complex

/-! # The real centralizer slice of a regular elliptic Harris similitude -/

noncomputable section

open Algebra AlgebraicGeometry CategoryTheory NumberField Opposite
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.MatrixRepresentation
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "M" B:max => Matrix (Fin n) (Fin n) B
local notation "Gℝ" => baseChanged ℚ ℝ D.rationalGroupScheme
local notation "Gℂ" => baseChanged ℚ ℂ D.rationalGroupScheme

local instance (B : CommAlgCat ℂ) : Algebra ℚ B :=
  Algebra.compHom B (algebraMap ℚ ℂ)

local instance (B : CommAlgCat ℂ) : IsScalarTower ℚ ℂ B :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance : IsAffine (Gℂ).X.left := isAffine_of_isAffineHom (Gℂ).X.hom

private def complexChart (τ : E →+* ℝ) : ℂ ⊗[ℚ] A →ₐ[ℂ] M ℂ :=
  (AlgHom.fst ℂ (M ℂ) (M ℂ)).comp
    ((Pi.evalAlgHom ℂ _ τ).comp (C.complexMatrixEquiv D.totallyRealBasis).toAlgHom)

omit [IsScalarTower ℚ K A] in
private theorem complexChart_tmul (τ : E →+* ℝ) (z : ℂ) (a : A) :
    complexChart D C τ (z ⊗ₜ[ℚ] a) = z • C.evaluation a τ := by
  change (C.complexMatrixEquiv D.totallyRealBasis (z ⊗ₜ[ℚ] a) τ).1 = _
  rw [HarrisSignatureCharts.complexMatrixEquiv_tmul]

private def complexChartCoefficients (τ : E →+* ℝ) (B : Type) [CommRing B]
    [Algebra ℂ B] [Algebra ℚ B] [IsScalarTower ℚ ℂ B] : B ⊗[ℚ] A →ₐ[B] M B :=
  let e : M ℂ →ₐ[ℚ] M B := (IsScalarTower.toAlgHom ℚ ℂ B).mapMatrix
  let f := e.comp (((complexChart D C τ).restrictScalars ℚ).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] ℂ ⊗[ℚ] A))
  Algebra.TensorProduct.lift (Algebra.ofId B (M B)) f
    (fun b a => Algebra.commutes b (f a))

omit [IsScalarTower ℚ K A] in
private theorem complexChartCoefficients_tmul (τ : E →+* ℝ) {B : Type} [CommRing B]
    [Algebra ℂ B] [Algebra ℚ B] [IsScalarTower ℚ ℂ B] (b : B) (a : A) :
    complexChartCoefficients D C τ B (b ⊗ₜ[ℚ] a) =
      b • (C.evaluation a τ).map (algebraMap ℂ B) := by
  change algebraMap B (M B) b *
    ((complexChart D C τ ((1 : ℂ) ⊗ₜ[ℚ] a)).map (algebraMap ℂ B)) = _
  rw [complexChart_tmul, one_smul, Algebra.smul_def]

omit [IsScalarTower ℚ K A] in
private theorem complexChartCoefficients_naturality (τ : E →+* ℝ) {B B' : Type}
    [CommRing B] [CommRing B'] [Algebra ℂ B] [Algebra ℂ B']
    [Algebra ℚ B] [Algebra ℚ B'] [IsScalarTower ℚ ℂ B] [IsScalarTower ℚ ℂ B']
    (f : B →ₐ[ℂ] B')
    (x : B ⊗[ℚ] A) :
    complexChartCoefficients D C τ B'
        (Algebra.TensorProduct.map (f.restrictScalars ℚ) (AlgHom.id ℚ A) x) =
      (complexChartCoefficients D C τ B x).map f := by
  induction x using TensorProduct.inductionOn with
  | tmul b a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.restrictScalars_apply, AlgHom.id_apply,
        complexChartCoefficients_tmul]
      ext i j
      simp
  | add x y hx hy =>
      simp only [map_add, hx, hy, Matrix.map_add _ (map_add _)]

omit [IsScalarTower ℚ K A] in
private theorem complexChartCoefficients_complex (τ : E →+* ℝ) (x : ℂ ⊗[ℚ] A) :
    complexChartCoefficients D C τ ℂ x = complexChart D C τ x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
      rw [complexChartCoefficients_tmul, complexChart_tmul]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private def chartAffinePoints (τ : E →+* ℝ) (B : CommAlgCat ℂ) :
    (Gℂ).affinePoints B →* (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)).affinePoints B :=
  (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of ℂ) B).symm.toMonoidHom.comp
    ((Units.map (complexChartCoefficients D C τ B).toMonoidHom).comp
      (((σ).baseChange B).underlyingUnit.comp
        ((D.rationalAffinePointsEquiv (CommAlgCat.of ℚ B)).toMonoidHom.comp
          (Lie.affineBaseChangeEquiv ℚ ℂ D.rationalGroupScheme B).toMonoidHom)))

private theorem chartAffinePoints_naturality (τ : E →+* ℝ)
    {B B' : CommAlgCat ℂ} (f : B ⟶ B') (x : (Gℂ).affinePoints B) :
    chartAffinePoints D C τ B' ((Gℂ).affinePointMap f x) =
      (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)).affinePointMap f
        (chartAffinePoints D C τ B x) := by
  apply (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of ℂ) B').injective
  change _ = GeneralLinear.affinePointsEquiv _ _ _
    ((algSpec _).map f.op ≫ chartAffinePoints D C τ B x)
  rw [GeneralLinear.affinePointsEquiv_naturality]
  simp only [chartAffinePoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  rw [show (Gℂ).affinePointMap f x = Lie.affineMap Gℂ f.hom x from rfl,
    Lie.affineBaseChangeEquiv_naturality, Lie.affineMap_apply]
  rw [D.rationalAffinePointsEquiv_naturality (CommAlgCat.ofHom (f.hom.restrictScalars ℚ))]
  apply Units.ext
  exact complexChartCoefficients_naturality D C τ f.hom _

private def chartRepresentation (τ : E →+* ℝ) : MatrixRepresentation Gℂ (Fin n) := by
  let f := AffinePointIso.schemeHom fun B => chartAffinePoints D C τ B
  exact homOfPoints
    (fun _ => MonoidHom.mk' (fun x => x ≫ f)
      (AffinePointIso.mul_comp_schemeHom (chartAffinePoints D C τ)
        (chartAffinePoints_naturality D C τ)))
    (fun a x => Category.assoc a x f)

set_option backward.isDefEq.respectTransparency false in
private theorem chartRepresentation_affineMatrix (τ : E →+* ℝ) (B : CommAlgCat ℂ)
    (x : (Gℂ).affinePoints B) :
    (chartRepresentation D C τ).affineMatrix B x =
      Units.map (complexChartCoefficients D C τ B).toMonoidHom
        (((σ).baseChange B).underlyingUnit
          (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ B)
            (Lie.affineBaseChangeEquiv ℚ ℂ D.rationalGroupScheme B x))) := by
  rw [affineMatrix_apply, chartRepresentation, comp_homOfPoints]
  case hφ =>
    intro T T' a y
    exact Category.assoc a y _
  change GeneralLinear.affinePointsEquiv _ _ _
    (x ≫ AffinePointIso.schemeHom (fun B => chartAffinePoints D C τ B)) = _
  rw [AffinePointIso.comp_schemeHom (fun B => chartAffinePoints D C τ B)
    (chartAffinePoints_naturality D C τ)]
  exact MulEquiv.apply_symm_apply _ _

private def realPoint : rationalPoints Gℝ ≃* ((σ).baseChange ℝ).similitudes :=
  (baseChangeCoeffEquiv ℚ ℝ D.rationalGroupScheme).trans
    (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ))

private def complexPoint : rationalPoints Gℂ ≃* ((σ).baseChange ℂ).similitudes :=
  (baseChangeCoeffEquiv ℚ ℂ D.rationalGroupScheme).trans
    (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℂ))

local notation "fℂ" => CommAlgCat.ofHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)

private theorem rationalPointsMap_comp {k : Type} [Field k]
    {H G J : GroupScheme (Spec (CommRingCat.of k))}
    (f : H ⟶ G) (g : G ⟶ J) (x : rationalPoints H) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem towerIso_map_extend {k L F : Type} [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra k F] [Algebra L F] [IsScalarTower k L F]
    (G : GroupScheme (Spec (CommRingCat.of k))) (x : rationalPoints (baseChanged k L G)) :
    rationalPoints.map (towerBaseChangeIso k L F G).hom
        (rationalExtend L F (baseChanged k L G) x) = relativeRationalExtend k L F G x := by
  apply (baseChangeCoeffEquiv k F G).injective
  rw [baseChangeCoeffEquiv_towerBaseChangeIso, baseChangeCoeffEquiv_rationalExtend,
    coefficientBaseChangeEquiv_extend, coefficientBaseChangeEquiv_rationalCoeffEquiv,
    baseChangeCoeffEquiv_relativeRationalExtend]

private theorem tower_rationalMatrix_extend {k L F : Type} [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra k F] [Algebra L F] [IsScalarTower k L F]
    {G : GroupScheme (Spec (CommRingCat.of k))} {m : ℕ}
    (ρ : MatrixRepresentation (baseChanged k F G) (Fin m))
    (x : rationalPoints (baseChanged k L G)) :
    (ρ.restrict (towerBaseChangeIso k L F G).hom).rationalMatrix
        (rationalExtend L F (baseChanged k L G) x) =
      ρ.rationalMatrix (relativeRationalExtend k L F G x) :=
  (rationalMatrix_restrict ρ (towerBaseChangeIso k L F G).hom
    (rationalExtend L F (baseChanged k L G) x)).trans
      (congrArg ρ.rationalMatrix (towerIso_map_extend G x))

private theorem tower_rationalMatrix_extend_map {k L F : Type} [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra k F] [Algebra L F] [IsScalarTower k L F]
    {G : GroupScheme (Spec (CommRingCat.of k))} {m : ℕ}
    (ρ : MatrixRepresentation (baseChanged k F G) (Fin m))
    {H : GroupScheme (Spec (CommRingCat.of L))} (i : H ⟶ baseChanged k L G)
    (s : rationalPoints H) :
    ((ρ.restrict (towerBaseChangeIso k L F G).hom).rationalMatrix
        (rationalPoints.map ((GroupScheme.baseChange (baseMap L F)).map i)
          (rationalExtend L F H s)) : Matrix (Fin m) (Fin m) F) =
      ρ.rationalMatrix (relativeRationalExtend k L F G (rationalPoints.map i s)) :=
  Eq.trans
    (congrArg (fun y : rationalPoints (baseChanged L F (baseChanged k L G)) =>
      ((ρ.restrict (towerBaseChangeIso k L F G).hom).rationalMatrix y : Matrix (Fin m) (Fin m) F))
      (rationalExtend_map L F i s).symm)
    (congrArg Units.val (@tower_rationalMatrix_extend k L F _ _ _ _ _ _ _ G m ρ
      (rationalPoints.map i s)))

omit [IsScalarTower E K A] in
private theorem complexPoint_extendRealPoint (x : rationalPoints Gℝ) :
    complexPoint D (relativeRationalExtend ℚ ℝ ℂ D.rationalGroupScheme x) =
      (σ).baseChangeMap fℂ (realPoint D x) := by
  exact (congrArg (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℂ))
    (baseChangeCoeffEquiv_relativeRationalExtend ℚ ℝ ℂ D.rationalGroupScheme x)).trans
      (D.rationalAffinePointsEquiv_naturality fℂ
        (baseChangeCoeffEquiv ℚ ℝ D.rationalGroupScheme x))

omit [IsScalarTower ℚ K A] in
private theorem complexChartCoefficients_eq_split (τ : E →+* ℝ) (x : ℂ ⊗[ℚ] A) :
    complexChartCoefficients D C τ ℂ x =
      (C.scalarMatrixEquiv D.totallyRealBasis ℂ x τ).1 := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
      rw [complexChartCoefficients_tmul, C.scalarMatrixEquiv_tmul]
  | add x y hx hy =>
      simp only [map_add, Pi.add_apply, Prod.fst_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
private theorem chartRepresentation_rationalMatrix (τ : E →+* ℝ) (x : rationalPoints Gℂ) :
    (chartRepresentation D C τ).rationalMatrix x =
      (C.scalarGroupSplitting D.totallyRealBasis ℂ (complexPoint D x)).1 τ := by
  rw [Langlands.Plancherel.rationalMatrix_eq_affineMatrix, ← rationalCoeffEquiv_eq,
    chartRepresentation_affineMatrix]
  have h : Lie.affineBaseChangeEquiv ℚ ℂ D.rationalGroupScheme ℂ
      (rationalCoeffEquiv ℂ Gℂ x) = baseChangeCoeffEquiv ℚ ℂ D.rationalGroupScheme x := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
  rw [h]
  apply Units.ext
  exact complexChartCoefficients_eq_split D C τ _

set_option backward.isDefEq.respectTransparency false in
private theorem chartRepresentation_surjective (τ : E →+* ℝ) :
    Function.Surjective (chartRepresentation D C τ).rationalMatrix := by
  intro g
  let e := C.scalarGroupSplitting D.totallyRealBasis ℂ
  refine ⟨(complexPoint D).symm (e.symm (fun _ => g, 1)), ?_⟩
  rw [chartRepresentation_rationalMatrix, MulEquiv.apply_symm_apply]
  change (e (e.symm (fun _ => g, 1))).1 τ = g
  rw [MulEquiv.apply_symm_apply]

omit [IsScalarTower ℚ K A] in
private theorem firstScalarMatrix_changeCoefficients (τ : E →+* ℝ) (x : ℝ ⊗[ℚ] A) :
    let f := IsScalarTower.toAlgHom ℚ ℝ ℂ
    (C.scalarMatrixEquiv D.totallyRealBasis ℂ
      (AlgebraInvolution.changeCoefficients f x) τ).1 = D.realMatrixEquiv C x τ := by
  dsimp only
  have h : AlgebraInvolution.changeCoefficients (IsScalarTower.toAlgHom ℚ ℝ ℂ) x =
      (AlgebraInvolution.baseChangeTowerEquiv ℚ ℝ ℂ A).symm ((1 : ℂ) ⊗ₜ[ℝ] x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
        rw [AlgebraInvolution.changeCoefficients_tmul,
          AlgebraInvolution.baseChangeTowerEquiv_symm_tmul]
        simp [Algebra.smul_def]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  rw [h, HarrisSignatureCharts.scalarMatrixEquiv, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply, C.iteratedScalarMatrixEquiv_tmul]
  ext i j
  simp [CentralSimpleUnitaryData.realMatrixEquiv]

set_option backward.isDefEq.respectTransparency false in
private theorem chartRepresentation_extendRealPoint (τ : E →+* ℝ) (x : rationalPoints Gℝ) :
    ((chartRepresentation D C τ).rationalMatrix
      (relativeRationalExtend ℚ ℝ ℂ D.rationalGroupScheme x) : M ℂ) =
      KottwitzReal.pointMatrices D C (realPoint D x) τ := by
  rw [chartRepresentation_rationalMatrix, complexPoint_extendRealPoint,
    HarrisSignatureCharts.scalarGroupSplitting_matrix]
  exact firstScalarMatrix_changeCoefficients D C τ (realPoint D x).val.1.val

private theorem mem_center_relativeRationalExtend {k L F : Type}
    [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F] [Algebra L F]
    [IsScalarTower k L F] {G : GroupScheme (Spec (CommRingCat.of k))}
    {H : GroupScheme (Spec (CommRingCat.of L))} {f : H ⟶ baseChanged k L G}
    (hf : IsCentral f) (s : rationalPoints H) :
    relativeRationalExtend k L F G (rationalPoints.map f s) ∈
      Subgroup.center (rationalPoints (baseChanged k F G)) := by
  let e := (baseChangeCoeffEquiv k F G).trans (coefficientBaseChangeEquiv k L F G).symm
  apply Subgroup.comap_center_le_center e.injective
  change (coefficientBaseChangeEquiv k L F G).symm
      (baseChangeCoeffEquiv k F G (relativeRationalExtend k L F G (rationalPoints.map f s))) ∈
    Subgroup.center ((baseChanged k L G).affinePoints (CommAlgCat.of L F))
  rw [baseChangeCoeffEquiv_relativeRationalExtend, ← coefficientBaseChangeEquiv_rationalCoeffEquiv,
    ← coefficientBaseChangeEquiv_extend, MulEquiv.symm_apply_apply, rationalCoeffEquiv_map]
  let B := CommAlgCat.of L F
  let a := CommAlgCat.ofHom (Algebra.ofId L F)
  let v := rationalCoeffEquiv L H s
  have h := DFunLike.congr_fun (H.affinePointsTarget_naturality f a) v
  change GaloisPoint.extend L F (baseChanged k L G) (H.affinePointsTarget f _ v) = _ at h
  rw [h]
  apply Subgroup.mem_center_iff.mpr
  intro y
  exact (commute_of_mem_center
    (hf ((algSpec (CommRingCat.of L)).obj (op B)) (H.affinePointMap a v)) y).eq.symm

set_option maxHeartbeats 80000 in
private theorem realChart_scalar_of_central (τ : E →+* ℝ)
    {H : GroupScheme (Spec (CommRingCat.of ℝ))} {f : H ⟶ Gℝ}
    (hf : IsCentral f) (s : rationalPoints H) :
    ∃ z : ℂ, KottwitzReal.pointMatrices D C (realPoint D (rationalPoints.map f s)) τ =
      Matrix.scalar (Fin n) z := by
  let x := relativeRationalExtend ℚ ℝ ℂ D.rationalGroupScheme (rationalPoints.map f s)
  have hx : x ∈ Subgroup.center (rationalPoints Gℂ) :=
    @mem_center_relativeRationalExtend ℚ ℝ ℂ _ _ _ _ _ _ _ D.rationalGroupScheme H f hf s
  have hc : (chartRepresentation D C τ).rationalMatrix x ∈ Subgroup.center _ :=
    Subgroup.map_center_le_center (chartRepresentation_surjective D C τ) ⟨x, hx, rfl⟩
  obtain ⟨z, hz⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hc
  exact ⟨z, (chartRepresentation_extendRealPoint D C τ (rationalPoints.map f s)).symm.trans hz.symm⟩

omit [IsScalarTower ℚ K A] in
private theorem normSq_eq_multiplier_of_scalar (τ : E →+* ℝ)
    (g : (σ).Points ℝ) (z : ℂ) (j : Fin n)
    (hz : KottwitzReal.pointMatrices D C g τ = Matrix.scalar (Fin n) z) :
    Complex.normSq z = (((σ).baseChange ℝ).multiplier g : ℝ) := by
  let archInvolution := harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
  let x := C.realSimilitudesEquiv D.totallyRealBasis g
  let r := if τ = C.distinguished then n - 1 else n
  have h := congrFun ((archInvolution.mem_similitudes_iff x.val).mp x.property) τ
  change KottwitzReal.pointMatrices D C g τ *
      signatureAdjoint n r (KottwitzReal.pointMatrices D C g τ) =
    algebraMap ℝ (M ℂ) (archInvolution.multiplier x) at h
  have hmult : archInvolution.multiplier x = ((σ).baseChange ℝ).multiplier g :=
    C.realSimilitudesEquiv_multiplier D.totallyRealBasis g
  rw [hmult, hz] at h
  have hj := congrArg (fun m : M ℂ => m j j) h
  have hleft : ((Matrix.scalar (Fin n) z) * signatureAdjoint n r
      (Matrix.scalar (Fin n) z)) j j = z * star z := by
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, ComplexMatrix.signatureAdjoint_entry]
    by_cases hjr : j.val < r <;> simp [hjr]
  rw [hleft] at hj
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]
  simpa [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply] using hj

private theorem diagonalCharacters_rationalMatrix {k : Type} [Field k] {m : ℕ}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    {ρ : MatrixRepresentation G (Fin m)} {χ : Fin m → rationalCharacters T.toGrp}
    (h : HasTorusCharacterDiagonal ρ i χ) (s : rationalPoints T.toGrp) :
    (ρ.rationalMatrix (rationalPoints.map i s) : Matrix (Fin m) (Fin m) k) =
      Matrix.diagonal (fun a => (rationalCharacterEval (χ a) s : k)) := by
  rw [Langlands.Plancherel.rationalMatrix_eq_affineMatrix, ← rationalCoeffEquiv_eq,
    rationalCoeffEquiv_map, affinePointsTarget_apply, h]
  apply congrArg Matrix.diagonal
  funext a
  have hv := congrArg (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k k))
    (rationalCoeffEquiv_map k (χ a).toMul s).symm
  exact congrArg Units.val (hv.trans
    (GaloisPoint.gm_units_rationalCoeffEquiv k (rationalPoints.map (χ a).toMul s)))

private theorem gm_rationalPoints_baseChangeIso {k L : Type} [Field k] [Field L] [Algebra k L]
    (x : rationalPoints (baseChanged k L (Gm (Spec (CommRingCat.of k))).toGrp)) :
    Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of L)))
        (rationalPoints.map (Gm.baseChangeIso (baseMap k L)).hom x) =
      Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k L) (baseChangeCoeffEquiv k L _ x) := by
  rw [GaloisPoint.gm_units_baseChangeCoeffEquiv]
  apply Units.ext
  change (Scheme.ΓSpecIso (CommRingCat.of L)).hom
      (Gm.pointsEquiv _ _ (x ≫ (Gm.baseChangeIso (baseMap k L)).hom.hom.hom)).val =
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom (Gm.baseChangeUnitsEquiv (baseMap k L) _ x).val
  rw [Gm.pointsEquiv_baseChangeIso_hom]

private theorem rationalCharacterEval_baseChanged {k L : Type} [Field k] [Field L] [Algebra k L]
    {G : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ (Gm (Spec (CommRingCat.of k))).toGrp)
    (x : rationalPoints (baseChanged k L G)) :
    rationalCharacterEval (Additive.ofMul
      ((GroupScheme.baseChange (baseMap k L)).map f ≫ (Gm.baseChangeIso (baseMap k L)).hom)) x =
      Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k L)
        (G.affinePointsTarget f (CommAlgCat.of k L) (baseChangeCoeffEquiv k L G x)) := by
  rw [rationalCharacterEval_apply]
  change Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of L)))
    (rationalPoints.map ((GroupScheme.baseChange (baseMap k L)).map f ≫
      (Gm.baseChangeIso (baseMap k L)).hom) x) = _
  rw [rationalPointsMap_comp, gm_rationalPoints_baseChangeIso, baseChangeCoeffEquiv_map]

private def realMultiplierCharacter : rationalCharacters Gℝ :=
  Additive.ofMul ((GroupScheme.baseChange (baseMap ℚ ℝ)).map D.rationalMultiplier ≫
    (Gm.baseChangeIso (baseMap ℚ ℝ)).hom)

omit [IsScalarTower E K A] in
private theorem realMultiplierCharacter_apply (x : rationalPoints Gℝ) :
    rationalCharacterEval (realMultiplierCharacter D) x = ((σ).baseChange ℝ).multiplier (realPoint D x) :=
  (rationalCharacterEval_baseChanged D.rationalMultiplier x).trans
    (D.rationalMultiplier_characterUnits _ _)

local notation "chartℝℂ" τ:max =>
  MatrixRepresentation.restrict (chartRepresentation D C τ)
    (CategoryTheory.Iso.hom (towerBaseChangeIso ℚ ℝ ℂ D.rationalGroupScheme))

private theorem chartRepresentation_map_rationalExtend (τ : E →+* ℝ)
    {H : GroupScheme (Spec (CommRingCat.of ℝ))} (i : H ⟶ Gℝ) (s : rationalPoints H) :
    ((chartℝℂ τ).rationalMatrix
        (rationalPoints.map ((GroupScheme.baseChange (baseMap ℝ ℂ)).map i)
          (rationalExtend ℝ ℂ H s)) : M ℂ) =
      KottwitzReal.pointMatrices D C (realPoint D (rationalPoints.map i s)) τ :=
  Eq.trans (@tower_rationalMatrix_extend_map ℚ ℝ ℂ _ _ _ _ _ _ _ D.rationalGroupScheme n
    (chartRepresentation D C τ) H i s)
    (chartRepresentation_extendRealPoint D C τ (rationalPoints.map i s))

private theorem charpoly_conjugate_rationalMatrix {k : Type} [Field k] {m : ℕ}
    {G : GroupScheme (Spec (CommRingCat.of k))} (ρ : MatrixRepresentation G (Fin m))
    (q : rationalPoints (GeneralLinear.groupScheme (Fin m) (CommRingCat.of k)))
    (s : rationalPoints G) :
    ((ρ.conjugate q).rationalMatrix s : Matrix (Fin m) (Fin m) k).charpoly =
      (ρ.rationalMatrix s : Matrix (Fin m) (Fin m) k).charpoly := by
  rw [conjugate_rationalMatrix]
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_inv, Matrix.charpoly_units_conj]

private theorem conjugate_rationalMatrix_eq_scalar {k : Type} [Field k] {m : ℕ}
    {G : GroupScheme (Spec (CommRingCat.of k))} (ρ : MatrixRepresentation G (Fin m))
    (q : rationalPoints (GeneralLinear.groupScheme (Fin m) (CommRingCat.of k)))
    (s : rationalPoints G) (z : k)
    (hz : (ρ.rationalMatrix s : Matrix (Fin m) (Fin m) k) = Matrix.scalar (Fin m) z) :
    ((ρ.conjugate q).rationalMatrix s : Matrix (Fin m) (Fin m) k) = Matrix.scalar (Fin m) z := by
  let g := (standard (Fin m) (CommRingCat.of k)).rationalMatrix q
  rw [conjugate_rationalMatrix, Units.val_mul, Units.val_mul, hz]
  change (g : Matrix (Fin m) (Fin m) k) * Matrix.scalar (Fin m) z * (↑(g⁻¹) : Matrix (Fin m) (Fin m) k) = _
  rw [(Matrix.scalar_commute z (fun w => mul_comm z w) (g : Matrix (Fin m) (Fin m) k)).eq.symm,
    mul_assoc, g.mul_inv, mul_one]

open Langlands.Plancherel.TorusNormKernel (normCharacter normCharacter_eval)

local notation "b" => baseMap ℝ ℂ
local notation "complexTorus" T:max => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T

set_option backward.isDefEq.respectTransparency false in
private theorem normCharacter_eq_of_splitPointNorm
    {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine T.X.left]
    (i : T.toGrp ⟶ G) (hT : IsTorus T.toGrp) (ν : rationalCharacters G)
    (χ : rationalCharacters (baseChanged ℝ ℂ T.toGrp))
    (hval : ∀ (S : CommGroupScheme (Spec (CommRingCat.of ℝ))) (j : S.toGrp ⟶ T.toGrp),
      IsSplitSubtorus j → ∀ s : rationalPoints S.toGrp,
      Complex.normSq (rationalCharacterEval χ (rationalExtend ℝ ℂ T.toGrp
        (rationalPoints.map j s)) : ℂ) =
        (rationalCharacterEval ν (rationalPoints.map (j ≫ i) s) : ℝ)) :
    normCharacter (T := T.toGrp) χ = characterRestrict i ν := by
  let : IsAffineHom T.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : Smooth T.X.hom := hT.smooth
  obtain ⟨S, j, hj⟩ := exists_largestSplitSubtorus T
  let : IsAffine (Gm (Spec (CommRingCat.of ℝ))).X.left :=
    isAffine_of_isAffineHom (Gm (Spec (CommRingCat.of ℝ))).X.hom
  apply hj.characterRestrict_injective hT
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply hj.1.1.hom_ext_kpoints
  intro s
  apply (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of ℝ)))).injective
  change rationalCharacterEval (characterRestrict j (normCharacter (T := T.toGrp) χ)) s =
    rationalCharacterEval (characterRestrict j (characterRestrict i ν)) s
  apply Units.ext
  rw [rationalCharacterEval_characterRestrict, normCharacter_eval, Algebra.norm_complex_apply,
    rationalCharacterEval_characterRestrict, rationalCharacterEval_characterRestrict,
    ← rationalPointsMap_comp]
  exact hval S j hj.1 s

private theorem diagonalCharacterEval_eq_of_scalar {k : Type} [Field k] {m : ℕ}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}
    {ρ : MatrixRepresentation G (Fin m)}
    {q : rationalPoints (GeneralLinear.groupScheme (Fin m) (CommRingCat.of k))}
    {χ : Fin m → rationalCharacters T.toGrp}
    (hχ : HasTorusCharacterDiagonal (ρ.conjugate q) i χ) (s : rationalPoints T.toGrp)
    (z : k) (hz : (ρ.rationalMatrix (rationalPoints.map i s) : Matrix (Fin m) (Fin m) k) =
      Matrix.scalar (Fin m) z) (a : Fin m) :
    (rationalCharacterEval (χ a) s : k) = z := by
  have hconj := conjugate_rationalMatrix_eq_scalar ρ q (rationalPoints.map i s) z hz
  have hdiag := diagonalCharacters_rationalMatrix hχ s
  simpa only [Matrix.diagonal_apply_eq, Matrix.scalar_apply] using
    congrArg (fun m : Matrix (Fin m) (Fin m) k => m a a) (hdiag.symm.trans hconj)

set_option backward.isDefEq.respectTransparency false in
private theorem normCharacter_eq_of_scalar
    {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine T.X.left]
    (i : T.toGrp ⟶ G) (hT : IsTorus T.toGrp) (ν : rationalCharacters G)
    {ρ : MatrixRepresentation (baseChanged ℝ ℂ G) (Fin n)}
    {q : rationalPoints (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ))}
    {χ : Fin n → rationalCharacters (baseChanged ℝ ℂ T.toGrp)}
    (hχ : HasTorusCharacterDiagonal (T := complexTorus T) (ρ.conjugate q)
      ((GroupScheme.baseChange b).map i) χ) (a : Fin n)
    (hscalar : ∀ (S : CommGroupScheme (Spec (CommRingCat.of ℝ))) (j : S.toGrp ⟶ T.toGrp),
      IsSplitSubtorus j → ∀ s : rationalPoints S.toGrp, ∃ z : ℂ,
        (ρ.rationalMatrix (rationalPoints.map ((GroupScheme.baseChange b).map i)
          (rationalExtend ℝ ℂ T.toGrp (rationalPoints.map j s))) : M ℂ) = Matrix.scalar (Fin n) z ∧
        Complex.normSq z = (rationalCharacterEval ν (rationalPoints.map (j ≫ i) s) : ℝ)) :
    normCharacter (T := T.toGrp) (χ a) = characterRestrict i ν := by
  refine normCharacter_eq_of_splitPointNorm i hT ν (χ a) ?_
  intro S j hj s
  obtain ⟨z, hz, hzNorm⟩ := hscalar S j hj s
  have hzval := diagonalCharacterEval_eq_of_scalar hχ
    (rationalExtend ℝ ℂ T.toGrp (rationalPoints.map j s)) z hz a
  exact (congrArg Complex.normSq hzval).trans hzNorm

private theorem chartRepresentation_scalar_norm (τ : E →+* ℝ)
    {T S : GroupScheme (Spec (CommRingCat.of ℝ))}
    (i : T ⟶ Gℝ) (j : S ⟶ T) (hcentral : IsCentral (j ≫ i))
    (s : rationalPoints S) (a : Fin n) :
    ∃ z : ℂ, ((chartℝℂ τ).rationalMatrix (rationalPoints.map ((GroupScheme.baseChange b).map i)
        (rationalExtend ℝ ℂ T (rationalPoints.map j s))) : M ℂ) = Matrix.scalar (Fin n) z ∧
      Complex.normSq z = (rationalCharacterEval (realMultiplierCharacter D)
        (rationalPoints.map (j ≫ i) s) : ℝ) := by
  obtain ⟨z, hz⟩ := realChart_scalar_of_central D C τ hcentral s
  refine ⟨z, ?_, ?_⟩
  · have hcomp := congrArg (fun y : rationalPoints Gℝ =>
      KottwitzReal.pointMatrices D C (realPoint D y) τ) (rationalPointsMap_comp j i s)
    exact (chartRepresentation_map_rationalExtend D C τ i (rationalPoints.map j s)).trans
      (hcomp.symm.trans hz)
  · exact (normSq_eq_multiplier_of_scalar D C τ (realPoint D (rationalPoints.map (j ≫ i) s)) z a hz).trans
      (congrArg (fun u : ℝˣ => (u : ℝ))
        (realMultiplierCharacter_apply D (rationalPoints.map (j ≫ i) s))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem normCharacter_eq_realMultiplier (τ : E →+* ℝ)
    {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} (i : T.toGrp ⟶ Gℝ)
    (hT : IsTorus T.toGrp)
    (hcentral : ∀ (S : CommGroupScheme (Spec (CommRingCat.of ℝ))) (j : S.toGrp ⟶ T.toGrp),
      IsSplitSubtorus j → IsCentral (j ≫ i))
    [IsAffine T.X.left]
    {q : rationalPoints (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ))}
    {χ : Fin n → rationalCharacters (baseChanged ℝ ℂ T.toGrp)}
    (hχ : HasTorusCharacterDiagonal (T := complexTorus T) ((chartℝℂ τ).conjugate q)
      ((GroupScheme.baseChange b).map i) χ) (a : Fin n) :
    normCharacter (T := T.toGrp) (χ a) = characterRestrict i (realMultiplierCharacter D) :=
  normCharacter_eq_of_scalar i hT (realMultiplierCharacter D) hχ a
    (fun S j hj s => chartRepresentation_scalar_norm D C τ i j (hcentral S j hj) s a)

set_option backward.isDefEq.respectTransparency false in
private theorem normSq_root_eq_characterEval
    {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine T.X.left]
    (i : T.toGrp ⟶ G) (hT : IsSplitTorus (complexTorus T).toGrp)
    (ρ : MatrixRepresentation (baseChanged ℝ ℂ G) (Fin n))
    (ν : rationalCharacters G)
    (hnorm : ∀ {q : rationalPoints (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ))}
      {χ : Fin n → rationalCharacters (baseChanged ℝ ℂ T.toGrp)},
      HasTorusCharacterDiagonal (T := complexTorus T) (ρ.conjugate q)
        ((GroupScheme.baseChange b).map i) χ → ∀ a : Fin n,
      normCharacter (T := T.toGrp) (χ a) = characterRestrict i ν)
    (t : rationalPoints T.toGrp) (z : ℂ) {m : M ℂ}
    (hmat : (ρ.rationalMatrix (rationalPoints.map ((GroupScheme.baseChange b).map i)
      (rationalExtend ℝ ℂ T.toGrp t)) : M ℂ) = m)
    (hz : z ∈ m.charpoly.roots) :
    Complex.normSq z = (rationalCharacterEval ν (rationalPoints.map i t) : ℝ) := by
  let ic := (GroupScheme.baseChange b).map i
  obtain ⟨q, χ, hd⟩ := exists_hasTorusCharacterDiagonal (T := complexTorus T) ρ ic hT
  let s := rationalExtend ℝ ℂ T.toGrp t
  have hp :=
    (congrArg Matrix.charpoly (diagonalCharacters_rationalMatrix hd s)).symm.trans
      ((charpoly_conjugate_rationalMatrix ρ q (rationalPoints.map ic s)).trans
        (congrArg Matrix.charpoly hmat))
  have hz0 := (Polynomial.mem_roots'.mp hz).2
  rw [← hp, Matrix.charpoly_diagonal, Polynomial.IsRoot, Polynomial.eval_prod] at hz0
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz0
  obtain ⟨a, _, ha⟩ := Finset.prod_eq_zero_iff.mp hz0
  calc
    Complex.normSq z = Algebra.norm ℝ ((rationalCharacterEval (χ a) s : ℂ)) :=
      (congrArg Complex.normSq (sub_eq_zero.mp ha)).trans (Algebra.norm_complex_apply _).symm
    _ = (rationalCharacterEval (normCharacter (T := T.toGrp) (χ a)) t : ℝ) :=
      (normCharacter_eval (χ a) t).symm
    _ = _ := congrArg (fun u : ℝˣ => (u : ℝ))
      ((congrArg (fun ν' : rationalCharacters T.toGrp => rationalCharacterEval ν' t) (hnorm hd a)).trans
        (rationalCharacterEval_characterRestrict i ν t))

set_option backward.isDefEq.respectTransparency false in
private theorem spectralEllipticity_realPoint
    {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine T.X.left]
    (i : T.toGrp ⟶ Gℝ) (hT : IsTorus T.toGrp)
    (hcentral : ∀ (S : CommGroupScheme (Spec (CommRingCat.of ℝ))) (j : S.toGrp ⟶ T.toGrp),
      IsSplitSubtorus j → IsCentral (j ≫ i))
    (t : rationalPoints T.toGrp) :
    KottwitzReal.IsElliptic D C (realPoint D (rationalPoints.map i t)) := by
  intro τ z hz
  have hsplit : IsSplitTorus (complexTorus T).toGrp :=
    (hT.isRelativeTorus.baseChange b).isSplitTorus_of_isAlgClosed
  have hroot := normSq_root_eq_characterEval (G := Gℝ) (T := T) i hsplit
    (chartℝℂ τ) (realMultiplierCharacter D)
    (fun hd a => normCharacter_eq_realMultiplier D C τ i hT hcentral hd a)
    t z (chartRepresentation_map_rationalExtend D C τ i t) hz
  exact hroot.trans
    (congrArg (fun u : ℝˣ => (u : ℝ))
      (realMultiplierCharacter_apply D (rationalPoints.map i t)))

/-- Ellipticity of the containing real torus implies the spectral ellipticity
condition in every Harris matrix chart. -/
theorem spectralEllipticity_of_isElliptic (gamma₀ : (σ).similitudes) (hγ : IsElliptic D gamma₀) :
    KottwitzReal.IsElliptic D C ((σ).diagonalPoints ℝ gamma₀) := by
  obtain ⟨T, i, hi, hcentral, t, ht⟩ := hγ
  let : IsAffineHom T.X.hom := hi.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
  have ht' : realPoint D (rationalPoints.map i t) = (σ).diagonalPoints ℝ gamma₀ := ht
  exact (congrArg (KottwitzReal.IsElliptic D C) ht').mp
    (spectralEllipticity_realPoint D C i hi.1 hcentral t)

/-- The absolute-multiplier-one real slice of the centralizer of a regular elliptic
rational Harris similitude is compact. -/
theorem compactSpace_realSlice_of_isRegularElliptic
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) (gamma₀ : (σ).similitudes)
    (hreg : IsRegularRational D gamma₀) (he : IsElliptic D gamma₀) :
    CompactSpace ((σ).similitudeCentralizerInvolution gamma₀).realSlice := by
  let := D.finite
  let := D.simple
  let : CompactSpace (KottwitzReal.sliceCentralizer D ((σ).diagonalPoints ℝ gamma₀)) :=
    isCompact_iff_compactSpace.mp (KottwitzReal.isCompact_sliceCentralizer_of_isRegularElliptic D C
      ((KottwitzGlobal.rationalRegularityInCharts D gamma₀ hreg).1 C)
      (spectralEllipticity_of_isElliptic D C gamma₀ he))
  exact (KottwitzGlobal.centralizerSliceEquiv σ gamma₀).toHomeomorph.symm.compactSpace

end Langlands.Shimura.PEL.KottwitzPointCount
