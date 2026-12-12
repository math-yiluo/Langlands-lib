import Langlands.Representation.RealReductive.ComplexPrincipalSeriesTwistedCohomologyStatement
import Langlands.Representation.RealReductive.ComplexCoefficientDualTopWeightProof
import Langlands.Representation.RealReductive.ComplexCompactTangentComparisonProof
import Langlands.Representation.RealReductive.ComplexMatrixTangentQuotientProof
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction
import Langlands.Representation.Archimedean.ComplexJacquetBorel
import Langlands.Representation.Archimedean.ComplexPrincipalSeriesCompactFrobeniusProof
import Langlands.Representation.Archimedean.ExteriorPowerCircleTopWeightProof
import Langlands.Representation.Archimedean.HarishChandraTensorDerivative
import Langlands.Representation.Archimedean.HighestWeightCyclicIntertwiner
import Langlands.Representation.Archimedean.RelativeCohomologyEuler
import Langlands.Representation.Archimedean.RelativeCohomologyTensorIntertwiners
import Langlands.Representation.Archimedean.TensorCircleWeights
import Langlands.Representation.Archimedean.UnitaryFiniteAveraging
import Langlands.Representation.Archimedean.UnitaryMatrixDifferential

noncomputable section

open Langlands.Archimedean Langlands.Archimedean.Kostant Langlands.LocalFactor.Archimedean
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped BigOperators TensorProduct Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

private def diagonalPhase (n : ℕ) : (Fin n → Circle) →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun z := ComplexPrincipalSeriesExtension.phaseMatrix (fun i => (z i).toUnits)
  map_one' := by
    simpa using (ComplexPrincipalSeriesExtension.phaseMatrix_one (n := n))
  map_mul' z z' := by
    simpa only [Pi.mul_apply, map_mul] using
      ComplexPrincipalSeriesExtension.phaseMatrix_mul (fun i => (z i).toUnits)
        (fun i => (z' i).toUnits)

private theorem diagonalPhase_val {n : ℕ} (z : Fin n → Circle) :
    (diagonalPhase n z : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun i => (z i : ℂ)) := by
  rw [diagonalPhase, MonoidHom.coe_mk, OneHom.coe_mk, ComplexPrincipalSeriesExtension.phaseMatrix_val]
  congr 1
  funext i
  simp [ComplexGramFormula.phaseUnit_val, Circle.norm_coe]

private theorem continuous_diagonalPhase (n : ℕ) : Continuous (diagonalPhase n) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : Fin n → Circle =>
    (diagonalPhase n z : Matrix (Fin n) (Fin n) ℂ))
  simp_rw [diagonalPhase_val]
  exact (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).matrix_diagonal

private theorem continuous_compactDiagonalCircle {n : ℕ} (a : Fin n → ℤ) :
    Continuous (compactDiagonalCircle a) :=
  continuous_pi fun i => continuous_id.zpow (a i)

private def phaseGenerator {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => Complex.I * (a i : ℂ)

private theorem star_phaseGenerator {n : ℕ} (a : Fin n → ℤ) :
    star (phaseGenerator a) = -phaseGenerator a := by
  change (phaseGenerator a).conjTranspose = -phaseGenerator a
  rw [phaseGenerator, Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext i
  simp

private theorem diagonalPhase_exp {n : ℕ} (a : Fin n → ℤ) (t : ℝ) :
    diagonalPhase n (compactDiagonalCircle a (Circle.exp t)) =
      skewExp (t • phaseGenerator a) (star_real_smul_of_skew (star_phaseGenerator a) t) := by
  apply Subtype.ext
  rw [diagonalPhase_val, coe_skewExp, phaseGenerator, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
    Pi.exp_def]
  congr 1
  funext i
  change ((Circle.exp t ^ a i : Circle) : ℂ) = NormedSpace.exp (t • (Complex.I * (a i : ℂ)))
  rw [← Circle.exp_intCast_mul, Circle.coe_exp, Complex.exp_eq_exp_ℂ,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_intCast]
  congr 1
  ring

private theorem complexification_phaseGenerator {n : ℕ} (a : Fin n → ℤ) (X : MatrixAlgebra n)
    (hX : X () = phaseGenerator a) :
    complexification X = Complex.I • compactDiagonalGrading a := by
  apply HarrisUnitaryLieAlgebra.ext
  funext b
  cases b
  · change X () = Complex.I • Matrix.diagonal (fun i => ((a i : ℝ) : ℂ))
    rw [hX, phaseGenerator, ← Matrix.diagonal_smul]
    congr 1
  · change (X ()).map (starRingEnd ℂ) =
      Complex.I • Matrix.diagonal (fun i => ((-(a i : ℝ) : ℝ) : ℂ))
    rw [hX, phaseGenerator, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [smul_eq_mul, mul_comm]

/-- The derivative of the contragredient along the circle is negative transpose. -/
private theorem dualPhase_hasCircleDifferential {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)) (hR : ∀ g, R.toUnits g = g)
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρF : Representation ℂ R.maximalCompact W)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (hF : R.IsGKModule ρF dF)
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hdF : ∀ X : R.lieAlgebra, dF ((1 : ℂ) ⊗ₜ[ℝ] X) = ξ (complexification (X : MatrixAlgebra n)))
    (a : Fin n → ℤ) :
    HasCircleDifferential (((ρF.dual.comp eK.symm.toMonoidHom).comp (diagonalPhase n)).comp
      (compactDiagonalCircle a)) (contragredientLie ξ (compactDiagonalGrading a)) := by
  obtain ⟨X, hX, hγ⟩ :=
    (complexCompactTangentComparison n R hR eK heK).2.2.2 (phaseGenerator a) (star_phaseGenerator a)
  let k := eK.symm.toMonoidHom.comp ((diagonalPhase n).comp (compactDiagonalCircle a))
  have hk (t : ℝ) : k (Circle.exp t) =
      eK.symm (skewExp (t • phaseGenerator a) (star_real_smul_of_skew (star_phaseGenerator a) t)) :=
    congrArg eK.symm (diagonalPhase_exp a t)
  have ht : R.IsPairTangent (fun t => k (Circle.exp t)) ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    simpa only [hk] using hγ
  intro f ℓ
  obtain ⟨w, rfl⟩ := (Module.evalEquiv ℂ W).surjective ℓ
  have h := hF.2.2.1 (fun t => k (Circle.exp t)) ((1 : ℂ) ⊗ₜ[ℝ] X) ht w f
  rw [hdF, complexification_phaseGenerator a _ hX, map_smul] at h
  have hneg : HasDerivAt (fun t : ℝ => f (ρF (k (Circle.exp (-t))) w))
      (-f (Complex.I • ξ (compactDiagonalGrading a) w)) 0 := by
    have h' : HasDerivAt (fun t : ℝ => f (ρF (k (Circle.exp t)) w))
        (f (Complex.I • ξ (compactDiagonalGrading a) w)) (-(0 : ℝ)) := by
      simpa only [neg_zero, LinearMap.smul_apply] using h
    simpa [Function.comp_def] using h'.scomp 0 (hasDerivAt_neg 0)
  convert hneg using 1
  · funext t
    change f (ρF ((k (Circle.exp t))⁻¹) w) = f (ρF (k (Circle.exp (-t))) w)
    rw [Circle.exp_neg, map_inv k]
  · change ((Complex.I • contragredientLie ξ (compactDiagonalGrading a) f) w) =
      -f (Complex.I • ξ (compactDiagonalGrading a) w)
    simp [contragredientLie, LinearMap.dualMap_apply]

private theorem complexStandard_hasPairDifferential {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)) (hR : ∀ g, R.toUnits g = g)
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (ds : List ComplexCharacterData) (γ : ℝ → R.maximalCompact) (x : R.complexLieAlgebra)
    (hγ : R.IsPairTangent γ x)
    (v : kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n))
    (ℓ : Module.Dual ℂ (kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n))) :
    HasDerivAt (fun t => ℓ (complexStandardRep n ds (eK (γ t)) v))
      (ℓ (complexStandardLie n ds (eL x) v)) 0 := by
  obtain ⟨Y, rfl, h0, hderiv⟩ := (complexCompactTangentComparison n R hR eK heK).2.2.1 γ x hγ
  rw [heL]
  exact (isComplexGKModule_complexStandardModule n ds).2.2.1
    (fun t => eK (γ t)) ((Y : MatrixAlgebra n) ()) h0 hderiv v ℓ

private def positiveMatrixRoots (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

private theorem card_positiveMatrixRoots (n : ℕ) :
    (positiveMatrixRoots n).card = n * (n - 1) / 2 := by
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n)))
  rw [← Nat.choose_two_right]
  simpa [positiveMatrixRoots] using h

private def matrixCircleWeight {n : ℕ} (a : Fin n → ℤ) (ij : Fin n × Fin n) : ℤ :=
  a ij.1 - a ij.2

private theorem positiveWeightIndices_matrixCircleWeight {n : ℕ} {a : Fin n → ℤ}
    (ha : StrictAnti a) :
    positiveWeightIndices (matrixCircleWeight a) = positiveMatrixRoots n := by
  ext ij
  simp only [positiveWeightIndices, positiveMatrixRoots, Finset.mem_filter, Finset.mem_univ,
    true_and, matrixCircleWeight, sub_pos]
  exact ha.lt_iff_gt

private theorem card_zero_matrixCircleWeight {n : ℕ} {a : Fin n → ℤ} (ha : StrictAnti a) :
    (Finset.univ.filter fun ij => matrixCircleWeight a ij = 0).card = n := by
  have h : (Finset.univ.filter fun ij => matrixCircleWeight a ij = 0) =
      (Finset.univ : Finset (Fin n)).diag := by
    ext ij
    simp [matrixCircleWeight, sub_eq_zero, ha.injective.eq_iff]
  rw [h]
  simp

private def rootSumWeight {n : ℕ} (i : Fin n) : ℤ :=
  (n : ℤ) - 1 - 2 * (i : ℕ)

private def phaseCharacter {n : ℕ} (w : Fin n → ℤ) (z : Fin n → Circle) : ℂ :=
  ∏ i, (z i : ℂ) ^ w i

private theorem phaseCharacter_add {n : ℕ} (v w : Fin n → ℤ) (z : Fin n → Circle) :
    phaseCharacter (v + w) z = phaseCharacter v z * phaseCharacter w z := by
  rw [phaseCharacter, phaseCharacter, phaseCharacter, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (Circle.coe_ne_zero (z i)) _ _

private theorem phaseCharacter_compactDiagonalCircle {n : ℕ}
    (w a : Fin n → ℤ) (z : Circle) :
    phaseCharacter w (compactDiagonalCircle a z) = (z : ℂ) ^ (∑ i, w i * a i) := by
  have h (s : Finset (Fin n)) :
      (∏ i ∈ s, (z : ℂ) ^ (w i * a i)) = (z : ℂ) ^ (∑ i ∈ s, w i * a i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (Circle.coe_ne_zero z)]
  exact (Finset.prod_congr rfl fun i _ => by
    change (((z ^ a i : Circle) : ℂ) ^ w i) = _
    rw [Circle.coe_zpow, ← zpow_mul, mul_comm (a i)]).trans (h Finset.univ)

private theorem positiveMatrixRoots_filter_fst {n : ℕ} (i : Fin n) :
    ((positiveMatrixRoots n).filter fun ij => ij.1 = i) =
      ({i} : Finset (Fin n)) ×ˢ Finset.Ioi i := by
  ext ⟨j, k⟩
  simp only [positiveMatrixRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_singleton, Finset.mem_Ioi]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩

private theorem positiveMatrixRoots_filter_snd {n : ℕ} (i : Fin n) :
    ((positiveMatrixRoots n).filter fun ij => ij.2 = i) =
      Finset.Iio i ×ˢ ({i} : Finset (Fin n)) := by
  ext ⟨j, k⟩
  simp only [positiveMatrixRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_product, Finset.mem_singleton, Finset.mem_Iio]
  constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩

private theorem prod_positiveMatrixRoots_ratio {n : ℕ} (z : Fin n → Circle) :
    (∏ ij ∈ positiveMatrixRoots n, (z ij.1 : ℂ) / (z ij.2 : ℂ)) =
      phaseCharacter rootSumWeight z := by
  rw [Finset.prod_div_distrib,
    ← Finset.prod_fiberwise' (positiveMatrixRoots n) Prod.fst (fun i => (z i : ℂ)),
    ← Finset.prod_fiberwise' (positiveMatrixRoots n) Prod.snd (fun i => (z i : ℂ))]
  simp only [Finset.prod_const, positiveMatrixRoots_filter_fst, positiveMatrixRoots_filter_snd,
    Finset.card_product, Finset.card_singleton, one_mul, mul_one, Fin.card_Ioi, Fin.card_Iio]
  rw [← Finset.prod_div_distrib, phaseCharacter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (Circle.coe_ne_zero (z i)), rootSumWeight]
  congr 1
  have hi := i.isLt
  omega

private theorem sum_positiveMatrixRoots_weight {n : ℕ} (a : Fin n → ℤ) :
    (∑ ij ∈ positiveMatrixRoots n, matrixCircleWeight a ij) =
      ∑ i, rootSumWeight i * a i := by
  simp only [matrixCircleWeight, Finset.sum_sub_distrib]
  rw [← Finset.sum_fiberwise' (positiveMatrixRoots n) Prod.fst a,
    ← Finset.sum_fiberwise' (positiveMatrixRoots n) Prod.snd a, ← Finset.sum_sub_distrib]
  simp only [Finset.sum_const, positiveMatrixRoots_filter_fst, positiveMatrixRoots_filter_snd,
    Finset.card_product, Finset.card_singleton, one_mul, mul_one, Fin.card_Ioi, Fin.card_Iio,
    nsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, rootSumWeight]
  congr 1
  have hi := i.isLt
  omega

private def unitPhaseCircle (a : ℂˣ) : Circle :=
  ⟨(ComplexGramFormula.phaseUnit a : ℂ),
    mem_sphere_zero_iff_norm.mpr (ComplexGramFormula.norm_phaseUnit a)⟩

private theorem phaseMatrix_eq_diagonalPhase {n : ℕ} (a : Fin n → ℂˣ) :
    ComplexPrincipalSeriesExtension.phaseMatrix a = diagonalPhase n (fun i => unitPhaseCircle (a i)) := by
  apply Subtype.ext
  rw [diagonalPhase_val, ComplexPrincipalSeriesExtension.phaseMatrix_val]
  rfl

private theorem principalSeriesCharacter_on_phase {n : ℕ} (χ : Fin n → ComplexCharacterData)
    (a : Fin n → ℂˣ) :
    principalSeriesCharacter ℂ n (complexPositionCharacter (List.ofFn χ))
        (fun i => ComplexGramFormula.phaseUnit (a i)) =
      phaseCharacter (fun i => (χ i).weight) (fun i => unitPhaseCircle (a i)) := by
  rw [principalSeriesCharacter_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  simp [borelFactor, unitPhaseCircle, ComplexGramFormula.norm_phaseUnit]

private theorem unitPhaseCircle_toUnits (z : Circle) : unitPhaseCircle z.toUnits = z := by
  apply Subtype.ext
  simp [unitPhaseCircle, ComplexGramFormula.phaseUnit_val, Circle.norm_coe]

private theorem tangentAction_diagonalPhase_basis {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (e : (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ k x, e (R.harishChandraPair.tangentAction k x) =
      matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹)
    (z : Fin n → Circle) (ij : Fin n × Fin n) :
    let b := (Matrix.stdBasis ℂ (Fin n) (Fin n)).map e.symm
    R.harishChandraPair.tangentAction (eK.symm (diagonalPhase n z)) (b ij) =
      ((z ij.1 : ℂ) / (z ij.2 : ℂ)) • b ij := by
  dsimp only [Module.Basis.map_apply]
  apply e.injective
  have hval (a : Fin n → Circle) : matrixOf (eK.symm (diagonalPhase n a) : ComplexGroup n) =
      Matrix.diagonal (fun i => (a i : ℂ)) := by
    rw [← heK, MulEquiv.apply_symm_apply, diagonalPhase_val]
  have hinv := hval z⁻¹
  simp only [map_inv, Subgroup.coe_inv, Pi.inv_apply, Circle.coe_inv] at hinv
  rw [he, hval, hinv, e.map_smul, e.apply_symm_apply]
  obtain ⟨i, j⟩ := ij
  rw [Matrix.stdBasis_eq_single]
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  by_cases hs : i = s <;> by_cases ht : j = t <;>
    simp [hs, ht, div_eq_mul_inv]

private theorem tangentBasis_mem_circleWeightSpace {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (e : (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ k x, e (R.harishChandraPair.tangentAction k x) =
      matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹)
    (a : Fin n → ℤ) (ij : Fin n × Fin n) :
    ((Matrix.stdBasis ℂ (Fin n) (Fin n)).map e.symm) ij ∈
      circleWeightSpace (fun t => R.harishChandraPair.tangentAction
        (eK.symm (diagonalPhase n (compactDiagonalCircle a t)))) (matrixCircleWeight a ij) := by
  refine mem_circleWeightSpace.mpr (fun z => ?_)
  rw [tangentAction_diagonalPhase_basis R eK heK e he]
  change (((z ^ a ij.1 : Circle) : ℂ) / ((z ^ a ij.2 : Circle) : ℂ)) • _ =
    (z : ℂ) ^ matrixCircleWeight a ij • _
  rw [Circle.coe_zpow, Circle.coe_zpow, matrixCircleWeight, zpow_sub₀ (Circle.coe_ne_zero z)]

local instance matrixIndexLinearOrder (n : ℕ) : LinearOrder (Fin n × Fin n) :=
  LinearOrder.lift' (toLex : Fin n × Fin n ≃ Lex (Fin n × Fin n)) toLex.injective

private theorem exteriorPower_basis_map_of_eigenvectors
    {V ι : Type*} [AddCommGroup V] [Module ℂ V] [LinearOrder ι]
    {q : ℕ} (b : Module.Basis ι ℂ V) (T : Module.End ℂ V) (weight : ι → ℂ)
    (h : ∀ i, T (b i) = weight i • b i) (s : Set.powersetCard ι q) :
    exteriorPower.map q T (b.exteriorPower q s) =
      (∏ i ∈ s.val, weight i) • b.exteriorPower q s := by
  let f := Set.powersetCard.ofFinEmbEquiv.symm s
  have hw (i : Fin q) := h (f i)
  have hprod : (∏ i : Fin q, weight (f i)) = ∏ j ∈ s.val, weight j := by
    refine Finset.prod_bij (fun i _ => f i) (fun i _ => ?_)
      (fun i _ j _ hij => f.injective hij) (fun j hj => ?_) (fun _ _ => rfl)
    · exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩
    · obtain ⟨i, hi⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hj
      exact ⟨i, Finset.mem_univ _, hi⟩
  rw [exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family]
  change exteriorPower.ιMulti ℂ q (fun i => T (b (f i))) =
    (∏ i ∈ s.val, weight i) • exteriorPower.ιMulti ℂ q (fun i => b (f i))
  simp_rw [hw]
  rw [AlternatingMap.map_smul_univ, hprod]

private theorem tangentExteriorAction_diagonalPhase_top_basis {n q : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (e : (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ k x, e (R.harishChandraPair.tangentAction k x) =
      matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹)
    {a : Fin n → ℤ} (ha : StrictAnti a) (z : Fin n → Circle)
    (s : Set.powersetCard (Fin n × Fin n) q)
    (hpos : positiveMatrixRoots n ⊆ s.val)
    (hs : s.val ⊆ positiveMatrixRoots n ∪ Finset.univ.filter fun ij => matrixCircleWeight a ij = 0) :
    let b := ((Matrix.stdBasis ℂ (Fin n) (Fin n)).map e.symm).exteriorPower q
    R.harishChandraPair.tangentExteriorAction q (eK.symm (diagonalPhase n z)) (b s) =
      phaseCharacter rootSumWeight z • b s := by
  let b := (Matrix.stdBasis ℂ (Fin n) (Fin n)).map e.symm
  let ratio (ij : Fin n × Fin n) := (z ij.1 : ℂ) / (z ij.2 : ℂ)
  have hdiag : (∏ ij ∈ s.val \ positiveMatrixRoots n, ratio ij) = 1 := by
    refine Finset.prod_eq_one fun ij hij => ?_
    have h := Finset.mem_sdiff.mp hij
    have hzero := (Finset.mem_union.mp (hs h.1)).resolve_left h.2
    have heq : ij.1 = ij.2 :=
      ha.injective (sub_eq_zero.mp (Finset.mem_filter.mp hzero).2)
    simp [ratio, heq, Circle.coe_ne_zero]
  have hscalar : (∏ ij ∈ s.val, ratio ij) = phaseCharacter rootSumWeight z := by
    rw [← Finset.prod_sdiff hpos, hdiag, one_mul]
    exact prod_positiveMatrixRoots_ratio z
  exact (exteriorPower_basis_map_of_eigenvectors b _ ratio
    (tangentAction_diagonalPhase_basis R eK heK e he z) s).trans
      (congrArg (fun c : ℂ => c • b.exteriorPower q s) hscalar)

private theorem sum_weights_le_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℤ) (s : Finset ι) :
    (∑ i ∈ s, w i) ≤ ∑ i ∈ positiveWeightIndices w, w i := by
  let p := positiveWeightIndices w
  have hp (i : ι) : i ∈ p ↔ 0 < w i := by simp [p, positiveWeightIndices]
  calc
    _ ≤ ∑ i ∈ s ∩ p, w i := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left : s ∩ p ⊆ s)]
      exact add_le_of_nonpos_left (Finset.sum_nonpos fun i hi => le_of_not_gt fun h =>
        (Finset.mem_sdiff.mp hi).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1, (hp i).mpr h⟩))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun i hi _ => (hp i |>.mp hi).le

private theorem tangentExteriorAction_diagonalPhase_top {n q : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (e : (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ k x, e (R.harishChandraPair.tangentAction k x) =
      matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹)
    {a : Fin n → ℤ} (ha : StrictAnti a) (z : Fin n → Circle)
    {x : ⋀[ℂ]^q (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule)}
    (hx : x ∈ circleWeightSpace (fun t => R.harishChandraPair.tangentExteriorAction q
      (eK.symm (diagonalPhase n (compactDiagonalCircle a t)))) (∑ i, rootSumWeight i * a i)) :
    R.harishChandraPair.tangentExteriorAction q (eK.symm (diagonalPhase n z)) x =
      phaseCharacter rootSumWeight z • x := by
  let α t := R.harishChandraPair.tangentAction (eK.symm (diagonalPhase n (compactDiagonalCircle a t)))
  let b := (Matrix.stdBasis ℂ (Fin n) (Fin n)).map e.symm
  let w := matrixCircleWeight a
  have hp : positiveWeightIndices w = positiveMatrixRoots n :=
    positiveWeightIndices_matrixCircleWeight ha
  have htop : (∑ i ∈ positiveWeightIndices w, w i) = ∑ i, rootSumWeight i * a i := by
    rw [hp, sum_positiveMatrixRoots_weight]
  have hspan := (exteriorPowerCircleTopWeight α b w
    (tangentBasis_mem_circleWeightSpace R eK heK e he a) q).1
  have hx' := (congrArg (fun m => x ∈ circleWeightSpace
    (fun t => exteriorPower.map q (α t)) m) htop).mpr hx
  have hxspan := (congrArg (fun S => x ∈ S) hspan).mp hx'
  let T := R.harishChandraPair.tangentExteriorAction q (eK.symm (diagonalPhase n z))
  let F := T - phaseCharacter rootSumWeight z • LinearMap.id
  let S : Set (Set.powersetCard (Fin n × Fin n) q) :=
    {s | positiveWeightIndices w ⊆ s.val ∧
      s.val ⊆ positiveWeightIndices w ∪ Finset.univ.filter fun ij => w ij = 0}
  have hker : Submodule.span ℂ (b.exteriorPower q '' S) ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    have hs₁ := (congrArg (· ⊆ s.val) hp).mp hs.1
    have hs₂ := (congrArg (fun p => s.val ⊆ p ∪
      Finset.univ.filter fun ij => w ij = 0) hp).mp hs.2
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
      (tangentExteriorAction_diagonalPhase_top_basis R eK heK e he ha z s hs₁ hs₂))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hxspan))

private theorem topTensorWeightSpace_eq_map
    {U V ι : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Fintype ι] (b : Module.Basis ι ℂ U)
    (α : Circle → Module.End ℂ U) (β : Circle → Module.End ℂ V) (w : ι → ℤ)
    (hb : ∀ i, b i ∈ circleWeightSpace α (w i)) {m l : ℤ} (hm : ∀ i, w i ≤ m)
    (hl : ∀ k > l, circleWeightSpace β k = ⊥) {f : V} (hf : f ≠ 0)
    (hfspan : circleWeightSpace β l = Submodule.span ℂ {f}) :
    (circleWeightSpace α m).map ((TensorProduct.mk ℂ U V).flip f) =
      circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) (m + l) := by
  let T := (TensorProduct.mk ℂ U V).flip f
  let E := circleWeightSpace α m
  have hfm : f ∈ circleWeightSpace β l := hfspan.symm ▸ Submodule.mem_span_singleton_self f
  have hle : E.map T ≤ circleWeightSpace (fun z => TensorProduct.map (α z) (β z)) (m + l) := by
    rintro _ ⟨x, hx, rfl⟩
    exact tmul_mem_circleWeightSpace hx hfm
  have : Module.Finite ℂ U := Module.Finite.of_basis b
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [finrank_tensor_circleWeightSpace_top b w hb hm hl, hfspan, finrank_span_singleton hf, mul_one]
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one ℂ hf
  have hT : Function.Injective T := by
    apply Function.LeftInverse.injective (g := fun y => TensorProduct.rid ℂ U (p.lTensor U y))
    intro x
    change TensorProduct.rid ℂ U (p.lTensor U (x ⊗ₜ[ℂ] f)) = x
    simp [hp]
  change Module.finrank ℂ E ≤ Module.finrank ℂ (E.map T)
  have hrange : (T.comp E.subtype).range = E.map T := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hcomp : Function.Injective (T.comp E.subtype) := hT.comp E.subtype_injective
  rw [← hrange, LinearMap.finrank_range_of_inj hcomp]

open MeasureTheory TopologicalSpace in
private theorem exists_circleWeightProjection
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Circle V)
    (hρ : ∀ (ℓ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun z => ℓ (ρ z v)) (m : ℤ) :
    ∃ P : Module.End ℂ V,
      (∀ x, P x ∈ circleWeightSpace ρ m) ∧
      (∀ x ∈ circleWeightSpace ρ m, P x = x) ∧
      (∀ T : Module.End ℂ V, (∀ z x, T (ρ z x) = ρ z (T x)) →
        ∀ x, T (P x) = P (T x)) ∧
      ∀ (ℓ : V →ₗ[ℂ] ℂ) x, (∀ z, ℓ (ρ z x) = (z : ℂ) ^ m * ℓ x) →
        ℓ (P x) = ℓ x := by
  let := coordinateNormedAddCommGroup V
  let := coordinateNormedSpace V
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let μ : Measure Circle :=
    Measure.haarMeasure (⟨⟨Set.univ, isCompact_univ⟩, by simp⟩ : PositiveCompacts Circle)
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let F (x : V) (z : Circle) : V := (z : ℂ) ^ (-m) • ρ z x
  have hF (x : V) : Integrable (F x) μ := by
    have hc : Continuous (fun z : Circle => (z : ℂ) ^ (-m)) := by
      have h := continuous_subtype_val.comp (continuous_id.zpow (-m) :
        Continuous fun z : Circle => z ^ (-m))
      change Continuous (fun z : Circle => ((z ^ (-m) : Circle) : ℂ)) at h
      simpa only [Circle.coe_zpow] using h
    exact (hc.smul (continuous_of_continuous_coeff fun ℓ => hρ ℓ x)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcancel (z : Circle) : (z : ℂ) ^ (-m) * (z : ℂ) ^ m = 1 := by
    rw [← zpow_add₀ (Circle.coe_ne_zero z), neg_add_cancel, zpow_zero]
  have hintegral (T : Module.End ℂ V) (x : V) :
      T (∫ z, F x z ∂μ) = ∫ z, T (F x z) ∂μ :=
    ((LinearMap.toContinuousLinearMap T).integral_comp_comm (hF x)).symm
  let P : Module.End ℂ V :=
    { toFun := fun x => ∫ z, F x z ∂μ
      map_add' := fun x y => by
        simpa only [F, map_add, smul_add] using integral_add (hF x) (hF y)
      map_smul' := fun c x => by
        have he (z : Circle) : F (c • x) z = c • F x z := by
          dsimp only [F]
          rw [map_smul, smul_comm]
        simp only [he, integral_smul, RingHom.id_apply] }
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x
    refine mem_circleWeightSpace.mpr (fun z => ?_)
    have hshift (t : Circle) : ρ z (F x t) = (z : ℂ) ^ m • F x (z * t) := by
      dsimp only [F]
      simp only [Circle.coe_mul, mul_zpow, map_mul, Module.End.mul_apply, map_smul, smul_smul]
      rw [← mul_assoc, mul_comm ((z : ℂ) ^ m) ((z : ℂ) ^ (-m)), hcancel, one_mul]
    change ρ z (∫ t, F x t ∂μ) = (z : ℂ) ^ m • ∫ t, F x t ∂μ
    rw [hintegral]
    simp_rw [hshift]
    rw [integral_smul, integral_mul_left_eq_self (F x) z]
  · intro x hx
    have he (z : Circle) : F x z = x := by
      dsimp only [F]
      rw [mem_circleWeightSpace.mp hx z, smul_smul, hcancel, one_smul]
    change (∫ z, F x z ∂μ) = x
    simp only [he, integral_const, probReal_univ, one_smul]
  · intro T hT x
    have he (z : Circle) : T (F x z) = F (T x) z := by
      dsimp only [F]
      rw [map_smul, hT]
    change T (∫ z, F x z ∂μ) = ∫ z, F (T x) z ∂μ
    rw [hintegral]
    exact integral_congr_ae (Filter.Eventually.of_forall he)
  · intro ℓ x hℓ
    have he (z : Circle) : ℓ (F x z) = ℓ x := by
      dsimp only [F]
      rw [map_smul, hℓ, smul_eq_mul, ← mul_assoc, hcancel, one_mul]
    calc
      ℓ (P x) = ∫ z, ℓ (F x z) ∂μ :=
        (ℓ.toContinuousLinearMap.integral_comp_comm (hF x)).symm
      _ = ℓ x := by simp only [he, integral_const, probReal_univ, one_smul]

private theorem compactIntertwiner_ext {n : ℕ} (ds : List ComplexCharacterData)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {η : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {T S : η.IntertwiningMap (complexStandardRep n ds)}
    (h : ∀ v, kFiniteEval (complexStandardModule n ds) 1 (T v) =
      kFiniteEval (complexStandardModule n ds) 1 (S v)) : T = S := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply ComplexPermutation.kFiniteEval_one_separating ds
  intro k
  rw [map_sub, map_sub, sub_eq_zero]
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [← T.isIntertwining, ← S.isIntertwining]
  exact h _

private theorem compactIntertwiner_eval_phase {n : ℕ} (χ : Fin n → ComplexCharacterData)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (hη : ∀ (ℓ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun k => ℓ (η k v))
    (T : η.IntertwiningMap (complexStandardRep n (List.ofFn χ)))
    (z : Fin n → Circle) (v : V) :
    let e := kFiniteEval (complexStandardModule n (List.ofFn χ)) 1
    e (T (η (diagonalPhase n z) v)) = phaseCharacter (fun i => (χ i).weight) z * e (T v) := by
  let e := kFiniteEval (complexStandardModule n (List.ofFn χ)) 1
  let ℓ := e.comp T.toLinearMap
  have h := (complexPrincipalSeriesCompactFrobenius n (List.ofFn χ) η hη ℓ).mp
    ⟨T, fun _ => rfl, fun S hS => compactIntertwiner_ext _ hS⟩ (fun i => (z i).toUnits) v
  have hz : (fun i => unitPhaseCircle (z i).toUnits) = z :=
    funext fun i => unitPhaseCircle_toUnits (z i)
  rw [phaseMatrix_eq_diagonalPhase, principalSeriesCharacter_on_phase, hz] at h
  exact h

private def principalIntertwiners_topDualEquiv {n : ℕ} (χ : Fin n → ComplexCharacterData)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (hη : ∀ (ℓ : V →ₗ[ℂ] ℂ) (v : V), Continuous fun k => ℓ (η k v))
    (a : Fin n → ℤ)
    (hphase : ∀ (z : Fin n → Circle) (x : V),
      x ∈ circleWeightSpace (fun t => η (diagonalPhase n (compactDiagonalCircle a t)))
        (∑ i, (χ i).weight * a i) →
      η (diagonalPhase n z) x = phaseCharacter (fun i => (χ i).weight) z • x) :
    η.IntertwiningMap (complexStandardRep n (List.ofFn χ)) ≃ₗ[ℂ]
      Module.Dual ℂ (circleWeightSpace (fun t => η (diagonalPhase n (compactDiagonalCircle a t)))
        (∑ i, (χ i).weight * a i)) := by
  let ds := List.ofFn χ
  let e := kFiniteEval (complexStandardModule n ds) 1
  let w := fun i => (χ i).weight
  let τ := η.comp (diagonalPhase n)
  let σ := τ.comp (compactDiagonalCircle a)
  let μ := ∑ i, w i * a i
  let E := circleWeightSpace σ μ
  have hσ (ℓ : V →ₗ[ℂ] ℂ) (x : V) : Continuous fun t => ℓ (σ t x) :=
    (hη ℓ x).comp ((continuous_diagonalPhase n).comp (continuous_compactDiagonalCircle a))
  let F : η.IntertwiningMap (complexStandardRep n ds) →ₗ[ℂ] Module.Dual ℂ E :=
    { toFun := fun T => (e.comp T.toLinearMap).comp E.subtype
      map_add' := fun T S => LinearMap.ext fun x => e.map_add (T x) (S x)
      map_smul' := fun c T => LinearMap.ext fun x => e.map_smul c (T x) }
  refine LinearEquiv.ofBijective F ?_
  obtain ⟨P, hP, hfix, hcomm, hℓP⟩ := exists_circleWeightProjection σ hσ μ
  let P' : V →ₗ[ℂ] E := P.codRestrict E hP
  refine ⟨?_, ?_⟩
  · intro T S hTS
    have hproj (U : η.IntertwiningMap (complexStandardRep n ds)) (x : V) :
        e (U (P x)) = e (U x) := by
      apply hℓP (e.comp U.toLinearMap) x
      intro t
      have h := compactIntertwiner_eval_phase χ η hη U (compactDiagonalCircle a t) x
      dsimp only at h
      rw [phaseCharacter_compactDiagonalCircle] at h
      exact h
    apply compactIntertwiner_ext ds
    intro x
    exact (hproj T x).symm.trans ((congrFun (congrArg DFunLike.coe hTS) (P' x)).trans (hproj S x))
  · intro f
    let ℓ := f.comp P'
    have ht (z : Fin n → Circle) (x : V) :
        ℓ (τ z x) = phaseCharacter w z * ℓ x := by
      have hc (t : Circle) (y : V) : τ z (σ t y) = σ t (τ z y) := by
        change τ z (τ (compactDiagonalCircle a t) y) = τ (compactDiagonalCircle a t) (τ z y)
        rw [← Module.End.mul_apply, ← map_mul, mul_comm z, map_mul, Module.End.mul_apply]
      have he : P' (τ z x) = phaseCharacter w z • P' x := by
        apply Subtype.ext
        exact (hcomm (τ z) hc x).symm.trans (hphase z (P x) (hP x))
      change f (P' (τ z x)) = phaseCharacter w z * f (P' x)
      rw [he, map_smul, smul_eq_mul]
    have h (z : Fin n → ℂˣ) (x : V) :
        ℓ (η (ComplexPrincipalSeriesExtension.phaseMatrix z) x) =
          principalSeriesCharacter ℂ n (complexPositionCharacter ds)
            (fun i => ComplexGramFormula.phaseUnit (z i)) * ℓ x := by
      rw [phaseMatrix_eq_diagonalPhase]
      change ℓ (τ (fun i => unitPhaseCircle (z i)) x) = _
      exact (ht _ _).trans (congrArg (· * ℓ x) (principalSeriesCharacter_on_phase χ z).symm)
    obtain ⟨T, hT, _⟩ := (complexPrincipalSeriesCompactFrobenius n ds η hη ℓ).mpr h
    refine ⟨T, LinearMap.ext fun x => ?_⟩
    have hx : P' x = x := Subtype.ext (hfix x x.property)
    have he := hT x
    change e (T x) = f (P' x) at he
    exact he.trans (congrArg f hx)

private theorem continuous_exteriorCoeff
    {K U : Type*} [TopologicalSpace K] [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (α : K → Module.End ℂ U) (hα : ∀ (x : U) (l : U →ₗ[ℂ] ℂ), Continuous fun k => l (α k x))
    (q : ℕ) (x : ⋀[ℂ]^q U) (l : (⋀[ℂ]^q U) →ₗ[ℂ] ℂ) :
    Continuous fun k => l (exteriorPower.map q (α k) x) := by
  have hx : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ q (M := U))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    let b := Module.finBasis ℂ U
    let f := (l.compAlternatingMap (exteriorPower.ιMulti ℂ q)).toMultilinearMap
    have h (k : K) :
        l (exteriorPower.map q (α k) (exteriorPower.ιMulti ℂ q x)) =
          ∑ j : Fin q → Fin (Module.finrank ℂ U),
            (∏ i, b.coord (j i) (α k (x i))) * f (fun i => b (j i)) := by
      rw [exteriorPower.map_apply_ιMulti]
      change f (fun i => α k (x i)) = _
      calc
        _ = f (fun i => ∑ j, b.coord j (α k (x i)) • b j) := by
          congr 1
          funext i
          exact (b.sum_repr (α k (x i))).symm
        _ = _ := by
          rw [f.map_sum]
          simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
    simp_rw [h]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_finsetProd _ fun i _ => hα (x i) (b.coord (j i))).mul continuous_const
  | zero =>
    simpa only [map_zero] using (continuous_const : Continuous fun _ : K => (0 : ℂ))
  | add y z _ _ hy hz =>
    simp only [map_add]
    exact hy.add hz
  | smul a y _ hy => simpa only [map_smul, smul_eq_mul] using hy.const_mul a

private def intertwiningMapReindex
    {K : Type*} {U : Type*} {V : Type*} {M : Type*} [Group K] [Group U] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid M] [Module ℂ M] (e : K ≃* U)
    (α : Representation ℂ K V) (β : Representation ℂ U M) :
    α.IntertwiningMap (β.comp e.toMonoidHom) ≃ₗ[ℂ]
      Representation.IntertwiningMap (α.comp e.symm.toMonoidHom) β where
  toFun T := ⟨T.toLinearMap, fun k => by simpa using T.isIntertwining' (e.symm k)⟩
  invFun T := ⟨T.toLinearMap, fun k => by simpa using T.isIntertwining' (e k)⟩
  left_inv _ := Representation.IntertwiningMap.ext rfl
  right_inv _ := Representation.IntertwiningMap.ext rfl
  map_add' _ _ := Representation.IntertwiningMap.ext rfl
  map_smul' _ _ := Representation.IntertwiningMap.ext rfl

private abbrev principalSource {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρF : Representation ℂ R.maximalCompact W) (q : ℕ) :=
  ((R.harishChandraPair.tangentExteriorAction q).tprod ρF.dual).comp eK.symm.toMonoidHom

private theorem principalSource_continuous {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (hcK : Continuous eK.symm)
    (e : (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ k x, e (R.harishChandraPair.tangentAction k x) =
      matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρF : Representation ℂ R.maximalCompact W)
    (hF : ∀ (x : W) (l : W →ₗ[ℂ] ℂ), Continuous fun k => l (ρF k x))
    (q : ℕ) :
    let η := principalSource R eK ρF q
    let V := (⋀[ℂ]^q (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule)) ⊗[ℂ]
      Module.Dual ℂ W
    ∀ (x : V) (l : V →ₗ[ℂ] ℂ), Continuous fun k => l (η k x) := by
  let α := R.harishChandraPair.tangentAction.comp eK.symm.toMonoidHom
  have hval (k : Matrix.unitaryGroup (Fin n) ℂ) :
      matrixOf (eK.symm k : ComplexGroup n) = (k : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← heK, MulEquiv.apply_symm_apply]
  have hinv (k : Matrix.unitaryGroup (Fin n) ℂ) :
      matrixOf ((eK.symm k : ComplexGroup n)⁻¹) =
        (k⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val := by
    rw [← Subgroup.coe_inv, ← map_inv, hval]
  have hα (x : _) (l : Module.Dual ℂ _) : Continuous fun k => l (α k x) := by
    have h (k : Matrix.unitaryGroup (Fin n) ℂ) : l (α k x) =
        (l.comp e.symm.toLinearMap) ((k : Matrix (Fin n) (Fin n) ℂ) * e x *
          (k⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) := by
      have h := he (eK.symm k) x
      rw [hval, hinv] at h
      change l (α k x) = l (e.symm _)
      rw [← h, e.symm_apply_apply]
      rfl
    simp_rw [h]
    have hk : Continuous (fun k : Matrix.unitaryGroup (Fin n) ℂ =>
        (k : Matrix (Fin n) (Fin n) ℂ)) := continuous_subtype_val
    exact (l.comp e.symm.toLinearMap).toContinuousLinearMap.continuous.comp
      ((hk.matrix_mul continuous_const).matrix_mul (hk.comp continuous_inv))
  let β := ρF.dual.comp eK.symm.toMonoidHom
  have hβ (f : Module.Dual ℂ W) (l : Module.Dual ℂ (Module.Dual ℂ W)) :
      Continuous fun k => l (β k f) := by
    obtain ⟨w, rfl⟩ := (Module.evalEquiv ℂ W).surjective l
    change Continuous fun k : Matrix.unitaryGroup (Fin n) ℂ => f (ρF (eK.symm k)⁻¹ w)
    exact (hF w f).comp (continuous_inv.comp hcK)
  let αq := (R.harishChandraPair.tangentExteriorAction q).comp eK.symm.toMonoidHom
  have := FiniteDimensional.of_injective e.toLinearMap e.injective
  dsimp only
  intro x l
  exact continuous_coeff_tprod αq β (continuous_exteriorCoeff α hα q) hβ x l

private theorem tensorMap_smul_of_mem_map
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ U) (S : Module.End ℂ V) (E : Submodule ℂ U) (f : V) (a b : ℂ)
    {x : U ⊗[ℂ] V} (hx : x ∈ E.map ((TensorProduct.mk ℂ U V).flip f))
    (hT : ∀ y ∈ E, T y = a • y) (hS : S f = b • f) :
    TensorProduct.map T S x = (a * b) • x := by
  obtain ⟨y, hy, rfl⟩ := hx
  change TensorProduct.map T S (y ⊗ₜ[ℂ] f) = (a * b) • (y ⊗ₜ[ℂ] f)
  rw [TensorProduct.map_tmul, hT y hy, hS, TensorProduct.smul_tmul_smul]

set_option maxHeartbeats 650000 in
/-- The inducing torus character occurs in the source at the sum of the two top circle
weights. Its multiplicity is the number of ways to select the remaining diagonal factors. -/
private theorem principalSource_topWeight {n : ℕ} (a : Fin n → ℤ) (ha : StrictAnti a)
    (χ : Fin n → ComplexCharacterData)
    (hχ : ∀ i, (χ i).weight = 2 * baseChangeWeight a false i + (n : ℤ) - 1 - 2 * (i : ℕ))
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)) (hR : ∀ g, R.toUnits g = g)
    (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (e : (R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule) ≃ₗ[ℂ]
      Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ k x, e (R.harishChandraPair.tangentAction k x) =
      matrixOf (k : ComplexGroup n) * e x * matrixOf (k : ComplexGroup n)⁻¹)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρF : Representation ℂ R.maximalCompact W)
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W) (hF : R.IsGKModule ρF dF)
    (ξ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hi : IsIrreducibleLieRepresentation ξ)
    (hw : IsHarrisUnitaryHighestWeight ξ (fun b => baseChangeWeight a (!b)))
    (hdF : ∀ X : R.lieAlgebra, dF ((1 : ℂ) ⊗ₜ[ℝ] X) =
      ξ (complexification (X : MatrixAlgebra n))) :
    let Q := R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule
    let w := fun i => (χ i).weight
    let ν := fun i => 2 * baseChangeWeight a false i
    let μ := ∑ i, w i * a i
    let m := ∑ i, rootSumWeight i * a i
    let r := n * (n - 1) / 2
    ∃ f : Module.Dual ℂ W, f ≠ 0 ∧
      circleWeightSpace (fun t => ρF.dual (eK.symm (diagonalPhase n (compactDiagonalCircle a t))))
        (∑ i, ν i * a i) = Submodule.span ℂ {f} ∧
      ∀ q : ℕ,
        let η := principalSource R eK ρF q
        let σ : Circle → Module.End ℂ ((⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W) :=
          fun t => η (diagonalPhase n (compactDiagonalCircle a t))
        let E := circleWeightSpace σ μ
        E = (circleWeightSpace (fun t => R.harishChandraPair.tangentExteriorAction q
          (eK.symm (diagonalPhase n (compactDiagonalCircle a t)))) m).map
          ((TensorProduct.mk ℂ (⋀[ℂ]^q Q) (Module.Dual ℂ W)).flip f) ∧
        Module.finrank ℂ E = (if r ≤ q then n.choose (q - r) else 0) ∧
        (∀ (z : Fin n → Circle) x, x ∈ E →
          η (diagonalPhase n z) x = phaseCharacter w z • x) ∧
        ∀ k : ℤ, μ < k →
          circleWeightSpace (V := (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W) σ k = ⊥ := by
  intro Q w ν μ m r
  let l := ∑ i, ν i * a i
  let wt := fun b => baseChangeWeight a (!b)
  let τ := (ρF.dual.comp eK.symm.toMonoidHom).comp (diagonalPhase n)
  let β := fun t => τ (compactDiagonalCircle a t)
  have hν : (fun i => -wt false i.rev + wt true i) = ν := by
    funext i
    simp only [wt, Bool.not_false, Bool.not_true, baseChangeWeight, Bool.false_eq_true,
      ↓reduceIte, ν]
    ring
  have hwχ : w = rootSumWeight + ν := by
    funext i
    change (χ i).weight = rootSumWeight i + ν i
    rw [hχ i]
    simp only [rootSumWeight, ν]
    ring
  have hμ : m + l = μ := by
    change (∑ i, rootSumWeight i * a i) + (∑ i, ν i * a i) = ∑ i, w i * a i
    rw [hwχ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_mul (rootSumWeight i) (ν i) (a i)).symm
  have hdual := complexCoefficientDualTopWeight n W ξ wt hi hw τ
    (dualPhase_hasCircleDifferential R hR eK heK ρF dF hF ξ hdF) a ha
  change ∃ f : Module.Dual ℂ W, f ≠ 0 ∧
    circleWeightSpace β (∑ i, (-wt false i.rev + wt true i) * a i) = Submodule.span ℂ {f} ∧
    (∀ k : ℤ, (∑ i, (-wt false i.rev + wt true i) * a i) < k →
      circleWeightSpace β k = ⊥) ∧
    ∀ z, τ z f = phaseCharacter (fun i => -wt false i.rev + wt true i) z • f at hdual
  have hνi (i : Fin n) : -wt false i.rev + wt true i = ν i := congrFun hν i
  simp only [hνi] at hdual
  obtain ⟨f, hf, hfspan, hl, hfphase⟩ := hdual
  refine ⟨f, hf, hfspan, ?_⟩
  intro q η σ E
  let α := fun t => R.harishChandraPair.tangentAction
    (eK.symm (diagonalPhase n (compactDiagonalCircle a t)))
  let αq := fun t => exteriorPower.map q (α t)
  let b := (Matrix.stdBasis ℂ (Fin n) (Fin n)).map e.symm
  let v := matrixCircleWeight a
  let vq := fun s : Set.powersetCard (Fin n × Fin n) q => ∑ ij ∈ s.val, v ij
  have hb : ∀ ij, b ij ∈ circleWeightSpace α (v ij) :=
    tangentBasis_mem_circleWeightSpace R eK heK e he a
  have hp : positiveWeightIndices v = positiveMatrixRoots n :=
    positiveWeightIndices_matrixCircleWeight ha
  have hm : (∑ ij ∈ positiveWeightIndices v, v ij) = m := by
    rw [hp, sum_positiveMatrixRoots_weight]
  have hbq (s : Set.powersetCard (Fin n × Fin n) q) :
      b.exteriorPower q s ∈ circleWeightSpace αq (vq s) :=
    exteriorPower_basis_mem_circleWeightSpace b v hb s
  have hbound (s : Set.powersetCard (Fin n × Fin n) q) : vq s ≤ m :=
    (sum_weights_le_top v s.val).trans_eq hm
  have hdime : Module.finrank ℂ (circleWeightSpace αq m) =
      (if r ≤ q then n.choose (q - r) else 0) := by
    have h := (exteriorPowerCircleTopWeight α b v hb q).2
    change Module.finrank ℂ (circleWeightSpace αq (∑ ij ∈ positiveWeightIndices v, v ij)) =
      (if (positiveWeightIndices v).card ≤ q then
        (Finset.univ.filter fun ij => v ij = 0).card.choose (q - (positiveWeightIndices v).card)
      else 0) at h
    have hpos : (positiveWeightIndices v).card = r :=
      (congrArg Finset.card hp).trans (card_positiveMatrixRoots n)
    have hzero : (Finset.univ.filter fun ij => v ij = 0).card = n :=
      card_zero_matrixCircleWeight ha
    exact ((congrArg (fun k => Module.finrank ℂ (circleWeightSpace αq k)) hm).symm.trans h).trans
      (congrArg₂ (fun p z => if p ≤ q then z.choose (q - p) else 0) hpos hzero)
  have hmap := topTensorWeightSpace_eq_map (b.exteriorPower q) αq β vq hbq hbound hl hf hfspan
  have hweight := congrArg
    (circleWeightSpace (V := (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W) σ) hμ
  have hE : E = (circleWeightSpace αq m).map
      ((TensorProduct.mk ℂ (⋀[ℂ]^q Q) (Module.Dual ℂ W)).flip f) :=
    hweight.symm.trans hmap.symm
  refine ⟨hE, ?_, ?_, ?_⟩
  · have h := finrank_tensor_circleWeightSpace_top (b.exteriorPower q) vq hbq hbound hl
    have hdimf : Module.finrank ℂ (circleWeightSpace β l) = 1 :=
      (congrArg (fun S : Submodule ℂ (Module.Dual ℂ W) => Module.finrank ℂ S) hfspan).trans
        (finrank_span_singleton hf)
    exact ((congrArg (fun S : Submodule ℂ _ => Module.finrank ℂ S) hweight).symm.trans h).trans
      ((congrArg₂ Nat.mul hdime hdimf).trans (mul_one _))
  · intro z x hx
    let T := R.harishChandraPair.tangentExteriorAction q (eK.symm (diagonalPhase n z))
    let Ex := circleWeightSpace αq m
    have hxmap : x ∈ Ex.map ((TensorProduct.mk ℂ (⋀[ℂ]^q Q) (Module.Dual ℂ W)).flip f) :=
      (congrArg (fun S : Submodule ℂ ((⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W) => x ∈ S) hE).mp hx
    have hyphase (y : ⋀[ℂ]^q Q) (hy : y ∈ Ex) : T y = phaseCharacter rootSumWeight z • y :=
      tangentExteriorAction_diagonalPhase_top R eK heK e he ha z hy
    have hchar := (phaseCharacter_add rootSumWeight ν z).symm.trans
      (congrArg (fun c => phaseCharacter c z) hwχ.symm)
    exact (tensorMap_smul_of_mem_map T (τ z) Ex f _ _ hxmap hyphase (hfphase z)).trans
      (congrArg (· • x) hchar)
  · intro k hk
    exact tensor_circleWeightSpace_eq_bot_of_lt (b.exteriorPower q) vq hbq hbound hl
      (hμ.trans_lt hk)

/-- The complexified compact Lie algebra is the graph of negative transpose in the two
matrix factors. -/
private def compactLieLift {n : ℕ} :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ where
  __ := (ComplexMatrix.complexEquiv n).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.id.prod (-(Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ).toLinearMap))
  map_lie' {X Y} := by
    let e := ComplexMatrix.complexEquiv n
    apply e.injective
    change e (e.symm (⁅X, Y⁆, -(⁅X, Y⁆ : Matrix (Fin n) (Fin n) ℂ).transpose)) =
      e ⁅e.symm (X, -X.transpose), e.symm (Y, -Y.transpose)⁆
    rw [AlgEquiv.apply_symm_apply, ComplexGenericLarge.lie_eq_mul_sub, map_sub, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · change -(⁅X, Y⁆ : Matrix (Fin n) (Fin n) ℂ).transpose =
        -X.transpose * -Y.transpose - -Y.transpose * -X.transpose
      simp only [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, neg_mul_neg, neg_sub]

private theorem compactLieLift_of_skew {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℂ} (hY : star Y = -Y) :
    compactLieLift Y = (1 : ℂ) ⊗ₜ[ℝ] Y := by
  let e := ComplexMatrix.complexEquiv n
  apply e.injective
  change e (e.symm (Y, -Y.transpose)) = e ((1 : ℂ) ⊗ₜ[ℝ] Y)
  rw [AlgEquiv.apply_symm_apply, ComplexMatrix.complexEquiv_tmul, one_smul, one_smul]
  refine Prod.ext rfl ?_
  ext i j
  exact (congrArg (fun B : Matrix (Fin n) (Fin n) ℂ => B j i) hY).symm

private abbrev principalCompactLie (n : ℕ) (ds : List ComplexCharacterData) :=
  (complexStandardLie n ds).comp compactLieLift

private theorem principalCompact_hasDifferential (n : ℕ) (ds : List ComplexCharacterData) :
    HasUnitaryMatrixDifferential (complexStandardRep n ds) (principalCompactLie n ds).toLinearMap := by
  intro γ Y hY hγ₀ hγ v ℓ
  change HasDerivAt _ (ℓ (complexStandardLie n ds (compactLieLift Y) v)) 0
  rw [compactLieLift_of_skew hY]
  exact (isComplexGKModule_complexStandardModule n ds).2.2.1 γ Y hγ₀ hγ v ℓ

private theorem compact_preserves_lie {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V}
    (hρ : HasUnitaryMatrixDifferential ρ π) (S : Submodule ℂ V)
    (hS : ∀ k v, v ∈ S → ρ k v ∈ S)
    (X : Matrix (Fin n) (Fin n) ℂ) (v : V) (hv : v ∈ S) : π X v ∈ S := by
  have hskew (Y : Matrix (Fin n) (Fin n) ℂ) (hY : star Y = -Y) : π Y v ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    let γ := fun t : ℝ => skewExp (t • Y) (star_real_smul_of_skew hY t)
    have h := hρ γ Y hY (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY) v (ℓ.comp S.mkQ)
    have hzero (t : ℝ) : ℓ (S.mkQ (ρ (γ t) v)) = 0 :=
      ((congrArg ℓ ((Submodule.Quotient.mk_eq_zero S).mpr (hS _ _ hv))).trans (map_zero ℓ))
    have hc : HasDerivAt (fun t => ℓ (S.mkQ (ρ (γ t) v))) (0 : ℂ) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hzero)
    exact h.unique hc
  let Y : Matrix (Fin n) (Fin n) ℂ := skewAdjointPart ℝ X
  let H : Matrix (Fin n) (Fin n) ℂ := selfAdjointPart ℝ X
  let Z := (-Complex.I) • H
  have hY : star Y = -Y := skewAdjoint.mem_iff.mp (skewAdjointPart ℝ X).2
  have hH : star H = H := selfAdjoint.mem_iff.mp (selfAdjointPart ℝ X).2
  have hZ : star Z = -Z := by simp [Z, star_smul, hH, neg_smul]
  have hX : X = Y + Complex.I • Z := by
    rw [show Complex.I • Z = H by simp [Z, smul_smul, Complex.I_mul_I]]
    exact (StarModule.selfAdjointPart_add_skewAdjointPart ℝ X).symm.trans (add_comm H Y)
  rw [hX, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact S.add_mem (hskew Y hY) (S.smul_mem _ (hskew Z hZ))

private theorem lie_preserves_compact {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V}
    (hρ : HasUnitaryMatrixDifferential ρ π) (S : Submodule ℂ V) [FiniteDimensional ℂ S]
    (hS : ∀ X v, v ∈ S → π X v ∈ S)
    (k : Matrix.unitaryGroup (Fin n) ℂ) (v : V) (hv : v ∈ S) : ρ k v ∈ S := by
  obtain ⟨Y, hY, rfl⟩ := ComplexSphericalLieGroup.exists_skewExp_eq k
  let γ := fun t : ℝ => skewExp (t • Y) (star_real_smul_of_skew hY t)
  let B : Module.End ℂ S := (π Y).restrict (hS Y)
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  let f (t : ℝ) : Module.Dual ℂ S := (ℓ.comp S.mkQ).comp ((ρ (γ t)).comp S.subtype)
  have h0 : f 0 = 0 := by
    ext u
    change ℓ (S.mkQ (ρ (γ 0) u.val)) = 0
    rw [show γ 0 = 1 from skewExp_zero_smul hY, map_one, Module.End.one_apply,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr u.property, map_zero]
  have hderiv (t : ℝ) (ν : Module.Dual ℂ (Module.Dual ℂ S)) :
      HasDerivAt (fun s => ν (f s)) (ν (B.dualMap (f t))) t := by
    obtain ⟨u, rfl⟩ := (Module.evalEquiv ℂ S).surjective ν
    exact ComplexSphericalLieGroup.hasDerivAt_shift ρ hY (π Y)
      (hρ γ Y hY (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY)) (ℓ.comp S.mkQ) u.val t
  have h := eq_zero_of_linear_coefficient_ode B.dualMap f hderiv h0 1
  have h1 : γ 1 = skewExp Y hY := Subtype.ext (by simp [γ, coe_skewExp])
  have he := congrArg (fun L : Module.Dual ℂ S => L ⟨v, hv⟩) h
  change ℓ (S.mkQ (ρ (γ 1) v)) = 0 at he
  rwa [h1] at he

private def diagonalGrading {n : ℕ} (a : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => (a i : ℂ)

private theorem compact_circle_hasDifferential {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V}
    {π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.End ℂ V}
    (hρ : HasUnitaryMatrixDifferential ρ π) (a : Fin n → ℤ) :
    HasCircleDifferential ((ρ.comp (diagonalPhase n)).comp (compactDiagonalCircle a))
      (π (diagonalGrading a)) := by
  intro v ℓ
  let Y := phaseGenerator a
  let hY := star_phaseGenerator a
  let γ := fun t : ℝ => skewExp (t • Y) (star_real_smul_of_skew hY t)
  have h := hρ γ Y hY (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY) v ℓ
  have hY' : Y = Complex.I • diagonalGrading a := by
    rw [diagonalGrading, ← Matrix.diagonal_smul]
    rfl
  rw [hY', map_smul] at h
  have hγ (t : ℝ) : γ t = diagonalPhase n (compactDiagonalCircle a (Circle.exp t)) :=
    (diagonalPhase_exp a t).symm
  change HasDerivAt (fun t => ℓ (ρ (diagonalPhase n (compactDiagonalCircle a (Circle.exp t))) v))
    (ℓ (Complex.I • π (diagonalGrading a) v)) 0
  simpa only [hγ, LinearMap.smul_apply] using h

private theorem lie_diagonalGrading_single {n : ℕ} (a : Fin n → ℤ) (i j : Fin n) :
    ⁅diagonalGrading a, Matrix.single i j (1 : ℂ)⁆ =
      (matrixCircleWeight a (i, j) : ℂ) • Matrix.single i j (1 : ℂ) := by
  ext p q
  simp only [diagonalGrading, Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, matrixCircleWeight, Int.cast_sub]
  by_cases hp : i = p <;> by_cases hq : j = q <;> simp [hp, hq]

private theorem lie_eigenvalue_add {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) {X Y : Matrix (Fin n) (Fin n) ℂ}
    {l₀ l₁ : ℂ} {v : V} (hv : π X v = l₀ • v) (hXY : ⁅X, Y⁆ = l₁ • Y) :
    π X (π Y v) = (l₀ + l₁) • π Y v := by
  have h := LinearMap.congr_fun (π.map_lie X Y) v
  rw [hXY, map_smul, LinearMap.smul_apply, Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, hv, map_smul] at h
  rw [add_smul, add_comm]
  exact sub_eq_iff_eq_add.mp h.symm

private theorem intertwiner_range_weight_eq_zero {n : ℕ} (ds : List ComplexCharacterData)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (hη : ∀ (ℓ : Module.Dual ℂ V) (x : V), Continuous fun k => ℓ (η k x))
    (a : Fin n → ℤ) (m : ℤ)
    (hzero : circleWeightSpace (fun t => η (diagonalPhase n (compactDiagonalCircle a t))) m = ⊥)
    (T : η.IntertwiningMap (complexStandardRep n ds)) {y}
    (hy : y ∈ T.toLinearMap.range)
    (hym : y ∈ circleWeightSpace (fun t => complexStandardRep n ds
      (diagonalPhase n (compactDiagonalCircle a t))) m) : y = 0 := by
  let ηa := (η.comp (diagonalPhase n)).comp (compactDiagonalCircle a)
  have hηa (ℓ : Module.Dual ℂ V) (x : V) : Continuous fun t => ℓ (ηa t x) :=
    (hη ℓ x).comp ((continuous_diagonalPhase n).comp (continuous_compactDiagonalCircle a))
  obtain ⟨P, hP, _, _, hℓP⟩ := exists_circleWeightProjection ηa hηa m
  obtain ⟨x, rfl⟩ := hy
  have hPx : P x = 0 := (Submodule.mem_bot ℂ).mp
    ((congrArg (fun S : Submodule ℂ V => P x ∈ S) hzero).mp (hP x))
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro ℓ
  have he := hℓP (ℓ.comp T.toLinearMap) x (fun z => by
    change ℓ (T (ηa z x)) = (z : ℂ) ^ m * ℓ (T x)
    have hT := Representation.IntertwiningMap.isIntertwining η (complexStandardRep n ds) T
      (diagonalPhase n (compactDiagonalCircle a z)) x
    have he := mem_circleWeightSpace.mp hym z
    exact (congrArg ℓ (hT.trans he)).trans (by simp only [map_smul, smul_eq_mul,
      Representation.IntertwiningMap.toLinearMap_apply]))
  simpa only [hPx, map_zero, LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply]
    using he.symm

set_option maxHeartbeats 450000 in
/-- An image of a top vector has the prescribed infinitesimal diagonal character and
is killed by the positive root operators. -/
private theorem principalIntertwiner_topLie {n : ℕ} (ds : List ComplexCharacterData)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (η : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (hη : ∀ (ℓ : Module.Dual ℂ V) (x : V), Continuous fun k => ℓ (η k x))
    (a w : Fin n → ℤ) (ha : StrictAnti a)
    (hbound : ∀ k : ℤ, (∑ i, w i * a i) < k →
      circleWeightSpace (fun t => η (diagonalPhase n (compactDiagonalCircle a t))) k = ⊥)
    (T : η.IntertwiningMap (complexStandardRep n ds)) (x : V)
    (hphase : ∀ z, η (diagonalPhase n z) x = phaseCharacter w z • x) :
    let π := principalCompactLie n ds
    let μ := ∑ i, w i * a i
    π (diagonalGrading a) (T x) = (μ : ℂ) • T x ∧
    ∀ i j : Fin n, 0 ≤ matrixCircleWeight a (i, j) →
      π (Matrix.single i j (1 : ℂ)) (T x) = (if i = j then (w i : ℂ) else 0) • T x := by
  intro π μ
  let ρ := complexStandardRep n ds
  let y := T x
  have hρ := principalCompact_hasDifferential n ds
  have hdiag (c : Fin n → ℤ) : π (diagonalGrading c) y = ((∑ i, w i * c i : ℤ) : ℂ) • y := by
    have hd := compact_circle_hasDifferential hρ c
    have hm : y ∈ circleWeightSpace (fun t => ρ (diagonalPhase n (compactDiagonalCircle c t)))
        (∑ i, w i * c i) := by
      apply mem_circleWeightSpace.mpr
      intro z
      change ρ (diagonalPhase n (compactDiagonalCircle c z)) (T x) =
        (z : ℂ) ^ (∑ i, w i * c i) • T x
      rw [← T.isIntertwining, hphase, map_smul, phaseCharacter_compactDiagonalCircle]
    exact Module.End.mem_eigenspace_iff.mp
      ((congrArg (fun S => y ∈ S) (hd.circleWeightSpace_eq_eigenspace _)).mp hm)
  have hμ := hdiag a
  refine ⟨hμ, ?_⟩
  intro i j hij
  by_cases he : i = j
  · subst j
    let c : Fin n → ℤ := Pi.single i 1
    have h := hdiag c
    have hD : diagonalGrading c = Matrix.single i i (1 : ℂ) := by
      rw [diagonalGrading, ← Matrix.diagonal_single]
      apply congrArg Matrix.diagonal
      funext j
      by_cases hj : j = i
      · subst j
        simp [c]
      · simp [c, Pi.single_eq_of_ne hj]
    have hs : (∑ j, w j * c j) = w i := by
      rw [Finset.sum_eq_single i] <;> simp +contextual [c, Pi.single_eq_of_ne]
    exact (congrArg (fun K => π K y) hD).symm.trans
      (h.trans (congrArg (fun s : ℤ => (s : ℂ) • y) hs)) |>.trans (by simp [y])
  · let δ := matrixCircleWeight a (i, j)
    let E := Matrix.single i j (1 : ℂ)
    have hδ : 0 < δ := lt_of_le_of_ne hij (fun h => he (ha.injective (sub_eq_zero.mp h.symm)))
    have hshift := lie_eigenvalue_add π hμ (lie_diagonalGrading_single a i j)
    have hshift' : π (diagonalGrading a) (π E y) = ((μ + δ : ℤ) : ℂ) • π E y := by
      rw [Int.cast_add]
      exact hshift
    have hw : π E y ∈ circleWeightSpace (fun t => ρ (diagonalPhase n (compactDiagonalCircle a t)))
        (μ + δ) := by
      have hd := compact_circle_hasDifferential hρ a
      exact (congrArg (fun S => π E y ∈ S) (hd.circleWeightSpace_eq_eigenspace (μ + δ))).mpr
        (Module.End.mem_eigenspace_iff.mpr hshift')
    have hrange (k) (v) (hv : v ∈ T.toLinearMap.range) : ρ k v ∈ T.toLinearMap.range := by
      obtain ⟨u, rfl⟩ := hv
      exact ⟨η k u, Representation.IntertwiningMap.isIntertwining η ρ T k u⟩
    have hm : π E y ∈ T.toLinearMap.range :=
      compact_preserves_lie hρ T.toLinearMap.range hrange E y ⟨x, rfl⟩
    have hz := intertwiner_range_weight_eq_zero ds η hη a (μ + δ)
      (hbound _ (lt_add_of_pos_right _ hδ)) T hm hw
    simpa only [he, ↓reduceIte, zero_smul] using hz

private theorem cyclicLieSubmodule_le_of_stable
    {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (W : Submodule ℂ V)
    (hW : ∀ X v, v ∈ W → π X v ∈ W) {v : V} (hv : v ∈ W) :
    cyclicLieSubmodule π v ≤ W := by
  intro u hu
  obtain ⟨z, rfl⟩ := hu
  change UniversalEnvelopingAlgebra.lift ℂ π z v ∈ W
  obtain ⟨b, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ L) z
  let F := (UniversalEnvelopingAlgebra.lift ℂ π).comp (UniversalEnvelopingAlgebra.mkAlgHom ℂ L)
  change F b v ∈ W
  have hF (a : TensorAlgebra ℂ L) : ∀ w ∈ W, F a w ∈ W := by
    induction a using TensorAlgebra.induction with
    | algebraMap c =>
        intro w hw
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          Module.End.one_apply]
        exact W.smul_mem c hw
    | ι X =>
        intro w hw
        exact (congrArg (fun f : Module.End ℂ V => f w ∈ W)
          (UniversalEnvelopingAlgebra.lift_ι_apply' ℂ π X)).mpr (hW X w hw)
    | mul a b ha hb =>
        intro w hw
        rw [map_mul, Module.End.mul_apply]
        exact ha _ (hb w hw)
    | add a b ha hb =>
        intro w hw
        rw [map_add, LinearMap.add_apply]
        exact W.add_mem (ha w hw) (hb w hw)
  exact hF b v hv

set_option maxHeartbeats 650000 in
/-- The images of top vectors from finite compact representations lie on a common line.
The cyclic module generated by the pair of images has a one-dimensional top weight
space, which determines both compact evaluations at the identity. -/
private theorem principalIntertwiner_top_proportional {n : ℕ} (χ : Fin n → ComplexCharacterData)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (η : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (ξ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) W)
    (hη : ∀ (ℓ : Module.Dual ℂ V) (x : V), Continuous fun k => ℓ (η k x))
    (hξ : ∀ (ℓ : Module.Dual ℂ W) (x : W), Continuous fun k => ℓ (ξ k x))
    (a : Fin n → ℤ) (ha : StrictAnti a)
    (hηbound : ∀ k : ℤ, (∑ i, (χ i).weight * a i) < k →
      circleWeightSpace (fun t => η (diagonalPhase n (compactDiagonalCircle a t))) k = ⊥)
    (hξbound : ∀ k : ℤ, (∑ i, (χ i).weight * a i) < k →
      circleWeightSpace (fun t => ξ (diagonalPhase n (compactDiagonalCircle a t))) k = ⊥)
    (T : η.IntertwiningMap (complexStandardRep n (List.ofFn χ)))
    (U : ξ.IntertwiningMap (complexStandardRep n (List.ofFn χ))) (x : V) (x' : W)
    (hx : ∀ z, η (diagonalPhase n z) x = phaseCharacter (fun i => (χ i).weight) z • x)
    (hx' : ∀ z, ξ (diagonalPhase n z) x' = phaseCharacter (fun i => (χ i).weight) z • x')
    (hz : U x' ≠ 0) : ∃ c : ℂ, T x = c • U x' := by
  let ds := List.ofFn χ
  let w := fun i => (χ i).weight
  let μ := ∑ i, w i * a i
  let ρ := complexStandardRep n ds
  let π := principalCompactLie n ds
  let E := kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
  let y : E := T x
  let z : E := U x'
  let v : E × E := (y, z)
  let τ : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (E × E) :=
    { toFun := fun X => (π X).prodMap (π X)
      map_add' := by intro X Y; ext u <;> simp
      map_smul' := by intro c X; ext u <;> simp
      map_lie' := by
        intro X Y
        apply LinearMap.ext
        intro u
        exact Prod.ext (LinearMap.congr_fun (π.map_lie X Y) u.1)
          (LinearMap.congr_fun (π.map_lie X Y) u.2) }
  let ρ₂ := ρ.prod ρ
  have hρ := principalCompact_hasDifferential n ds
  have split (ℓ : Module.Dual ℂ (E × E)) (u : E × E) :
      ℓ u = ℓ (u.1, 0) + ℓ (0, u.2) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  have hρ₂ : HasUnitaryMatrixDifferential ρ₂ τ.toLinearMap := by
    intro γ X hX h0 hγ u ℓ
    have h₁ := hρ γ X hX h0 hγ u.1 (ℓ.comp (LinearMap.inl ℂ E E))
    have h₂ := hρ γ X hX h0 hγ u.2 (ℓ.comp (LinearMap.inr ℂ E E))
    convert h₁.add h₂ using 1
    · funext t
      exact split ℓ (ρ₂ (γ t) u)
    · exact split ℓ (τ X u)
  let F := T.toLinearMap.prodMap U.toLinearMap
  let B := F.range
  have hB (k) (u) (hu : u ∈ B) : ρ₂ k u ∈ B := by
    obtain ⟨s, rfl⟩ := hu
    exact ⟨(η k s.1, ξ k s.2), Prod.ext
      (Representation.IntertwiningMap.isIntertwining η ρ T k s.1)
      (Representation.IntertwiningMap.isIntertwining ξ ρ U k s.2)⟩
  let S := cyclicLieSubmodule τ v
  have hSB : S ≤ B :=
    cyclicLieSubmodule_le_of_stable τ B (compact_preserves_lie hρ₂ B hB) ⟨(x, x'), rfl⟩
  let _ : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSB
  have hS (k) (u) (hu : u ∈ S) : ρ₂ k u ∈ S :=
    lie_preserves_compact hρ₂ S (fun X _ hs => cyclicLieSubmodule_stable τ v X hs) k u hu
  let σ := ρ₂.subrepresentation S (fun k _ hu => hS k _ hu)
  have hσ (ℓ : Module.Dual ℂ S) (u : S) : Continuous fun k => ℓ (σ k u) := by
    obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
    obtain ⟨s, hs⟩ := hSB u.property
    have he (k : Matrix.unitaryGroup (Fin n) ℂ) :
        ℓ (σ k u) = ℓ' (T (η k s.1), U (ξ k s.2)) := by
      rw [← hℓ']
      change ℓ' (ρ₂ k u.val) = _
      rw [← hs]
      exact congrArg ℓ' (Prod.ext
        (Representation.IntertwiningMap.isIntertwining η ρ T k s.1).symm
        (Representation.IntertwiningMap.isIntertwining ξ ρ U k s.2).symm)
    let l₁ := ℓ'.comp ((LinearMap.inl ℂ E E).comp T.toLinearMap)
    let l₂ := ℓ'.comp ((LinearMap.inr ℂ E E).comp U.toLinearMap)
    have he' (k : Matrix.unitaryGroup (Fin n) ℂ) :
        ℓ (σ k u) = l₁ (η k s.1) + l₂ (ξ k s.2) := (he k).trans (split ℓ' _)
    simp_rw [he']
    exact (hη l₁ s.1).add (hξ l₂ s.2)
  let H := diagonalGrading a
  obtain ⟨hyH, hyE⟩ := principalIntertwiner_topLie ds η hη a w ha hηbound T x hx
  obtain ⟨hzH, hzE⟩ := principalIntertwiner_topLie ds ξ hξ a w ha hξbound U x' hx'
  have hvH : τ H v = (μ : ℂ) • v := Prod.ext hyH hzH
  let e₀ := (Fintype.equivFin (Fin n × Fin n)).symm
  let δ : Fin n × Fin n → ℝ := fun ij => (matrixCircleWeight a ij : ℝ)
  let e := (Tuple.sort (δ ∘ e₀)).trans e₀
  let b := (Matrix.stdBasis ℂ (Fin n) (Fin n)).reindex e.symm
  let grade := δ ∘ e
  have hb (i : Fin (Fintype.card (Fin n × Fin n))) : b i = Matrix.single (e i).1 (e i).2 1 := by
    rw [show b i = Matrix.stdBasis ℂ (Fin n) (Fin n) (e i) by simp [b],
      ← Matrix.stdBasis_eq_single]
  have hline (u : S) (hu : τ H u.val = (μ : ℂ) • u.val) :
      u.val ∈ Submodule.span ℂ {v} := by
    refine mem_highestLine_of_mem_cyclicLieSubmodule τ H (μ : ℂ) hvH hu u.property
      b grade (Tuple.monotone_sort (δ ∘ e₀)) ?_ ?_
    · intro i
      rw [hb]
      simpa only [grade, Function.comp_apply, δ, Complex.ofReal_intCast]
        using lie_diagonalGrading_single a (e i).1 (e i).2
    · intro i hi
      rw [hb]
      have hi' : 0 ≤ matrixCircleWeight a (e i) := by
        change (0 : ℝ) ≤ (matrixCircleWeight a (e i) : ℝ) at hi
        exact_mod_cast hi
      rw [show τ (Matrix.single (e i).1 (e i).2 1) v =
        (if (e i).1 = (e i).2 then (w (e i).1 : ℂ) else 0) • v from
          Prod.ext (hyE _ _ hi') (hzE _ _ hi')]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  let σa := (σ.comp (diagonalPhase n)).comp (compactDiagonalCircle a)
  obtain ⟨P, hP, _, _, hℓP⟩ := exists_circleWeightProjection σa
    (fun ℓ u => (hσ ℓ u).comp ((continuous_diagonalPhase n).comp
      (continuous_compactDiagonalCircle a))) μ
  let f : σ.IntertwiningMap ρ :=
    { toLinearMap := (LinearMap.fst ℂ E E).comp S.subtype
      isIntertwining' := fun _ => rfl }
  let g : σ.IntertwiningMap ρ :=
    { toLinearMap := (LinearMap.snd ℂ E E).comp S.subtype
      isIntertwining' := fun _ => rfl }
  let eval := kFiniteEval (complexStandardModule n ds) 1
  have hproj (A : σ.IntertwiningMap ρ) (u : S) : eval (A (P u)) = eval (A u) := by
    apply hℓP (eval.comp A.toLinearMap) u
    intro t
    have h := compactIntertwiner_eval_phase χ σ hσ A (compactDiagonalCircle a t) u
    dsimp only at h
    rw [phaseCharacter_compactDiagonalCircle] at h
    exact h
  have heval (u : S) : ∃ c : ℂ, eval (f u) = c * eval y ∧ eval (g u) = c * eval z := by
    have hp : (P u).val ∈ circleWeightSpace (fun t =>
        ρ₂ (diagonalPhase n (compactDiagonalCircle a t))) μ :=
      mem_circleWeightSpace.mpr (fun t => congrArg Subtype.val (mem_circleWeightSpace.mp (hP u) t))
    have hd := (compact_circle_hasDifferential hρ₂ a).circleWeightSpace_eq_eigenspace μ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (hline (P u) (Module.End.mem_eigenspace_iff.mp
        ((congrArg (fun B => (P u).val ∈ B) hd).mp hp)))
    refine ⟨c, (hproj f u).symm.trans ?_, (hproj g u).symm.trans ?_⟩
    · change eval (P u).val.1 = _
      rw [← hc]
      exact eval.map_smul c y
    · change eval (P u).val.2 = _
      rw [← hc]
      exact eval.map_smul c z
  let vS : S := ⟨v, mem_cyclicLieSubmodule τ v⟩
  have hzEval : eval z ≠ 0 := by
    intro hzero
    have hg : g = 0 := @compactIntertwiner_ext n ds S _ _ σ g 0 (fun u => by
      obtain ⟨c, _, hc⟩ := heval u
      change eval (g u) = eval 0
      rw [hc, hzero, mul_zero, map_zero])
    exact hz (congrArg (fun A : σ.IntertwiningMap ρ => A vS) hg)
  let c := eval y / eval z
  have hc : eval y = c * eval z := (div_mul_cancel₀ _ hzEval).symm
  have hfg : f = c • g := @compactIntertwiner_ext n ds S _ _ σ f (c • g) (fun u => by
    obtain ⟨d, hf, hg⟩ := heval u
    change eval (f u) = eval (c • g u)
    rw [map_smul, smul_eq_mul, hf, hg, hc]
    ring)
  exact ⟨c, congrArg (fun A : σ.IntertwiningMap ρ => A vS) hfg⟩

set_option maxHeartbeats 450000 in
private theorem principalIntertwiner_family_twistSign {n : ℕ} (χ : Fin n → ComplexCharacterData)
    {V : ℕ → Type*} [∀ q, AddCommGroup (V q)] [∀ q, Module ℂ (V q)]
    [∀ q, FiniteDimensional ℂ (V q)]
    (η : ∀ q, Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (V q))
    (hη : ∀ q (ℓ : Module.Dual ℂ (V q)) (x : V q), Continuous fun k => ℓ (η q k x))
    (a : Fin n → ℤ) (ha : StrictAnti a)
    (I : (complexStandardRep n (List.ofFn χ)).IntertwiningMap (complexStandardRep n (List.ofFn χ)))
    (hI : I.toLinearMap.comp I.toLinearMap = LinearMap.id)
    (hbound : ∀ q k, (∑ i, (χ i).weight * a i) < k →
      circleWeightSpace (fun t => η q (diagonalPhase n (compactDiagonalCircle a t))) k = ⊥)
    (hphase : ∀ q z (x : V q),
      x ∈ circleWeightSpace (fun t => η q (diagonalPhase n (compactDiagonalCircle a t)))
        (∑ i, (χ i).weight * a i) →
      η q (diagonalPhase n z) x = phaseCharacter (fun i => (χ i).weight) z • x)
    (r : ℕ) (hr : 0 < Module.finrank ℂ
      (circleWeightSpace (fun t => η r (diagonalPhase n (compactDiagonalCircle a t)))
        (∑ i, (χ i).weight * a i))) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      ∀ q (T : (η q).IntertwiningMap (complexStandardRep n (List.ofFn χ))) (x : V q),
        x ∈ circleWeightSpace (fun t => η q (diagonalPhase n (compactDiagonalCircle a t)))
          (∑ i, (χ i).weight * a i) → I (T x) = s • T x := by
  let F := principalIntertwiners_topDualEquiv χ (η r) (hη r) a (hphase r)
  let μ := ∑ i, (χ i).weight * a i
  let E₀ := circleWeightSpace (fun t => η r (diagonalPhase n (compactDiagonalCircle a t))) μ
  let b := Module.finBasis ℂ E₀
  let i : Fin (Module.finrank ℂ E₀) := ⟨0, hr⟩
  let x₀ := b i
  let T₀ := F.symm (b.coord i)
  have hx₀ : T₀ x₀.val ≠ 0 := by
    intro hzero
    have h := LinearMap.congr_fun (F.apply_symm_apply (b.coord i)) x₀
    change kFiniteEval (complexStandardModule n (List.ofFn χ)) 1 (T₀ x₀.val) = b.coord i (b i) at h
    rw [hzero, map_zero, b.coord_apply, b.repr_self, Finsupp.single_eq_same] at h
    exact zero_ne_one h
  have hphase₀ := fun z => hphase r z x₀.val x₀.property
  obtain ⟨s, hs⟩ := principalIntertwiner_top_proportional χ (η r) (η r) (hη r) (hη r)
    a ha (hbound r) (hbound r) (I.comp T₀) T₀ x₀.val x₀.val hphase₀ hphase₀ hx₀
  change I (T₀ x₀.val) = s • T₀ x₀.val at hs
  have hsq : s ^ 2 = 1 := by
    have hh := LinearMap.congr_fun hI (T₀ x₀.val)
    change I (I (T₀ x₀.val)) = T₀ x₀.val at hh
    apply smul_left_injective ℂ hx₀
    change (s ^ 2) • T₀ x₀.val = (1 : ℂ) • T₀ x₀.val
    rw [pow_two, mul_smul, one_smul, ← hs, ← map_smul, ← hs, hh]
  refine ⟨s, sq_eq_one_iff.mp hsq, ?_⟩
  intro q T x hx
  obtain ⟨c, hc⟩ := principalIntertwiner_top_proportional χ (η q) (η r) (hη q) (hη r)
    a ha (hbound q) (hbound r) T T₀ x x₀.val (fun z => hphase q z x hx) hphase₀ hx₀
  rw [hc, map_smul, hs, smul_comm c s]

private theorem dual_commutes_of_commutes {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (ρF : Representation ℂ K W) (A : Module.End ℂ W)
    (hA : ∀ k x, A (ρF k x) = ρF k (A x)) (k : K) (f : Module.Dual ℂ W) :
    A.dualMap (ρF.dual k f) = ρF.dual k (A.dualMap f) := by
  ext x
  change f (ρF k⁻¹ (A x)) = f (A (ρF k⁻¹ x))
  rw [hA]

private theorem dual_top_twistSign {W : Type*} [AddCommGroup W] [Module ℂ W]
    (β : Circle → Module.End ℂ (Module.Dual ℂ W)) (A : Module.End ℂ W)
    (hA : A.comp A = LinearMap.id)
    (hcomm : ∀ t f, A.dualMap (β t f) = β t (A.dualMap f))
    (m : ℤ) (f : Module.Dual ℂ W) (hf : f ≠ 0) (hline : circleWeightSpace β m = Submodule.span ℂ {f}) :
    ∃ b : ℂ, (b = 1 ∨ b = -1) ∧ A.dualMap f = b • f := by
  have hm : f ∈ circleWeightSpace β m :=
    (congrArg (fun S : Submodule ℂ (Module.Dual ℂ W) => f ∈ S) hline).mpr
      (Submodule.mem_span_singleton_self f)
  have hAf : A.dualMap f ∈ circleWeightSpace β m := mem_circleWeightSpace.mpr (fun z => by
    rw [← hcomm, mem_circleWeightSpace.mp hm z, map_smul])
  rw [hline] at hAf
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hAf
  have hAA : A.dualMap (A.dualMap f) = f := by
    ext x
    exact congrArg f (LinearMap.congr_fun hA x)
  have hsq : b ^ 2 = 1 := by
    apply smul_left_injective ℂ hf
    change (b ^ 2) • f = (1 : ℂ) • f
    rw [pow_two, mul_smul, one_smul, hb, ← map_smul, hb, hAA]
  exact ⟨b, sq_eq_one_iff.mp hsq, hb.symm⟩

section Cochains

variable {n : ℕ} (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
  (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ)
  (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (ds : List ComplexCharacterData)
  {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρF : Representation ℂ R.maximalCompact W)
  (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)

local notation "P" => R.harishChandraPair
local notation "ρ" => MonoidHom.comp (complexStandardRep n ds) eK.toMonoidHom
local notation "π" => LieHom.comp (complexStandardLie n ds) eL.toLieHom
set_option quotPrecheck false in
local notation "M" => ↥(kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n))
set_option quotPrecheck false in
local notation "C" => (P).cochains (Representation.tprod ρ ρF) (lieTensorRepresentation π dF)
set_option quotPrecheck false in
local notation "mkQ" => ((P).kAlgebra.toSubmodule.mkQ)

private theorem principalTensor_hasPairDifferential
    (hR : ∀ g, R.toUnits g = g)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (hF : R.IsGKModule ρF dF) :
    ∀ γ X, (P).IsTangent γ X → ∀ (v : M ⊗[ℂ] W) (ℓ : Module.Dual ℂ (M ⊗[ℂ] W)),
      HasDerivAt (fun t => ℓ (Representation.tprod ρ ρF (γ t) v))
        (ℓ (lieTensorRepresentation π dF X v)) 0 := by
  intro γ X hγ
  exact hasDerivAt_tprod_of_hasDerivAt (R.harishChandraPair_isCompatible.tangent_zero γ X hγ)
    (complexStandard_hasPairDifferential R hR eK eL heK heL ds γ X hγ)
    (hF.2.2.1 γ X hγ)

private def principalCochainsEquiv
    (hR : ∀ g, R.toUnits g = g)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (hF : R.IsGKModule ρF dF) (q : ℕ) :
    C q ≃ₗ[ℂ]
      Representation.IntertwiningMap
        (principalSource R eK ρF q)
        (complexStandardRep n ds) := by
  have hP := R.harishChandraPair_isCompatible
  let α := Representation.tprod ((P).tangentExteriorAction q) ρF.dual
  have E := intertwiningMapReindex eK α (complexStandardRep n ds)
  exact ((P).tensorCochainsEquivTangentIntertwiners ρ ρF _ hP
    (principalTensor_hasPairDifferential R eK eL ds ρF dF hR heK heL hF) q).trans E

private def coefficientContraction (V W : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] :
    V ⊗[ℂ] W ≃ₗ[ℂ] (Module.Dual ℂ W →ₗ[ℂ] V) :=
  TensorProduct.comm ℂ V W ≪≫ₗ
    TensorProduct.congr (Module.evalEquiv ℂ W) (LinearEquiv.refl ℂ V) ≪≫ₗ
    dualTensorHomEquiv ℂ (Module.Dual ℂ W) V

private theorem coefficientContraction_map {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (I : Module.End ℂ V)
    (A : Module.End ℂ W) (z : V ⊗[ℂ] W) (f : Module.Dual ℂ W) :
    coefficientContraction V W (TensorProduct.map I A z) f =
      I (coefficientContraction V W z (A.dualMap f)) := by
  refine TensorProduct.inductionOn z (fun v w => ?_) (fun z z' hz hz' => ?_)
  · simp [coefficientContraction, LinearMap.dualMap_apply]
  · simp only [map_add, LinearMap.add_apply, hz, hz']

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem principalCochainsEquiv_apply_wedge_tmul
    (hR : ∀ g, R.toUnits g = g)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (hF : R.IsGKModule ρF dF) (q : ℕ) (c : C q) (x : Fin q → R.complexLieAlgebra)
    (f : Module.Dual ℂ W) :
    ((@principalCochainsEquiv n R eK eL ds W ‹AddCommGroup W› ‹Module ℂ W›
      ‹FiniteDimensional ℂ W› ρF dF hR heK heL hF q).toFun c).toLinearMap
        (exteriorPower.ιMulti ℂ q (fun i => mkQ (x i)) ⊗ₜ[ℂ] f) =
      coefficientContraction M W (c.val x) f := by
  let E := R.harishChandraPair.cochainsEquivTangentIntertwiners
    («ρ» := Representation.tprod ρ ρF) («π» := lieTensorRepresentation π dF)
    R.harishChandraPair_isCompatible
    (principalTensor_hasPairDifferential R eK eL ds ρF dF hR heK heL hF) q
  have h := congrArg (fun c : C q => c.val x) (E.symm_apply_apply c)
  change (E.toFun c).toLinearMap (exteriorPower.ιMulti ℂ q (fun i => mkQ (x i))) = c.val x at h
  change coefficientContraction M W
    ((E.toFun c).toLinearMap (exteriorPower.ιMulti ℂ q (fun i => mkQ (x i)))) f = _
  rw [h]

private def principalSourceCoefficientEnd (q : ℕ) (A : Module.End ℂ W)
    (hA : ∀ k x, A (ρF k x) = ρF k (A x)) :
    Representation.IntertwiningMap (principalSource R eK ρF q) (principalSource R eK ρF q) where
  toLinearMap := TensorProduct.map LinearMap.id A.dualMap
  isIntertwining' k := by
    apply TensorProduct.ext'
    intro x f
    let k' := eK.symm k
    change TensorProduct.map LinearMap.id A.dualMap
        (TensorProduct.map ((P).tangentExteriorAction q k') (ρF.dual k') (x ⊗ₜ[ℂ] f)) =
      TensorProduct.map ((P).tangentExteriorAction q k') (ρF.dual k')
        (TensorProduct.map LinearMap.id A.dualMap (x ⊗ₜ[ℂ] f))
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, dual_commutes_of_commutes ρF A hA]

private theorem principalCompact_covariance
    (hR : ∀ g, R.toUnits g = g)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (k : R.maximalCompact) (X : R.complexLieAlgebra) (v : M) :
    ρ k (π X v) = π ((P).ad k X) (ρ k v) := by
  have hstar : (star (eK k) : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n)⁻¹ := by
    change (↑((eK k)⁻¹) : Matrix (Fin n) (Fin n) ℂ) = _
    rw [← map_inv eK, heK, Subgroup.coe_inv]
  have hbase (Y : R.lieAlgebra) :
      ρ k (π ((1 : ℂ) ⊗ₜ[ℝ] Y) v) =
        π ((P).ad k ((1 : ℂ) ⊗ₜ[ℝ] Y)) (ρ k v) := by
    have h := (isComplexGKModule_complexStandardModule n ds).2.2.2 (eK k)
      ((Y : MatrixAlgebra n) ()) v
    change complexStandardRep n ds (eK k) (complexStandardLie n ds
      (eL ((1 : ℂ) ⊗ₜ[ℝ] Y)) v) = complexStandardLie n ds
        (eL (R.pairAdjoint k ((1 : ℂ) ⊗ₜ[ℝ] Y))) (complexStandardRep n ds (eK k) v)
    rw [R.pairAdjoint_tmul, heL, heL]
    rw [hstar, heK] at h
    have hY : ((R.maximalCompactAdjoint k Y : R.lieAlgebra) : MatrixAlgebra n) () =
        matrixOf (k : ComplexGroup n) * (Y : MatrixAlgebra n) () * matrixOf (k : ComplexGroup n)⁻¹ := by
      rw [R.coe_maximalCompactAdjoint, hR]
      rfl
    rw [hY]
    exact h
  induction X using TensorProduct.inductionOn with
  | tmul z Y =>
      have h : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      simp only [map_smul, LinearMap.smul_apply, hbase]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

omit [FiniteDimensional ℂ W] in
private theorem principalTensor_covariance
    (hR : ∀ g, R.toUnits g = g)
    (heK : ∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n))
    (heL : ∀ X : R.lieAlgebra, eL ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()))
    (hF : R.IsGKModule ρF dF) (k : R.maximalCompact) (X : R.complexLieAlgebra) (v : M ⊗[ℂ] W) :
    Representation.tprod ρ ρF k (lieTensorRepresentation π dF X v) =
      lieTensorRepresentation π dF ((P).ad k X) (Representation.tprod ρ ρF k v) := by
  induction v using TensorProduct.inductionOn with
  | tmul v w =>
      simp only [Representation.tprod_apply, lieTensorRepresentation_tmul, map_add,
        TensorProduct.map_tmul, principalCompact_covariance R eK eL ds hR heK heL k X v,
        hF.2.2.2 k X w]
  | add v z hv hz => simp only [map_add, hv, hz]

private theorem tangentMap_cartan
    (hdag : ∀ a : MatrixAlgebra n, R.dagger a = compactInvolution n a)
    (e : (R.complexLieAlgebra ⧸ (P).kAlgebra.toSubmodule) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ x, e (mkQ (R.lieCartan.baseChange ℂ x)) = -e (mkQ x))
    (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra)
    (hD : ∀ X Y : R.lieAlgebra, (Y : MatrixAlgebra n) = -compactInvolution n (X : MatrixAlgebra n) →
      D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) (x : R.complexLieAlgebra) :
    mkQ (D x) = -mkQ x := by
  have h : D.toLinearMap = R.lieCartan.baseChange ℂ := by
    apply LinearMap.ext
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul z X =>
      have hz : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hz, map_smul, map_smul, LinearMap.baseChange_tmul]
      exact congrArg (z • ·) (hD X (R.lieCartan X) (by rw [R.coe_lieCartan, hdag]))
    | add x y hx hy => simp only [map_add, hx, hy]
  apply e.injective
  change e (mkQ (D.toLinearMap x)) = e (-mkQ x)
  rw [h, map_neg, he]

end Cochains

private theorem twistedDifferential_apply
    {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (D : L →ₗ⁅ℂ⁆ L) (S : Module.End ℂ V)
    (hS : ∀ X v, S (π (D X) v) = π X (S v))
    (q : ℕ) (c : L [⋀^Fin q]→ₗ[ℂ] V) (x : Fin (q + 1) → L) :
    chevalleyEilenbergDifferential π q (S.compAlternatingMap (c.compLinearMap D.toLinearMap)) x =
      S (chevalleyEilenbergDifferential π q c (fun i => D (x i))) := by
  simp only [chevalleyEilenbergDifferential_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.compLinearMap_apply, LieHom.coe_toLinearMap, map_add, map_sum, map_zsmul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (((-1 : ℤ) ^ (j : ℕ)) • ·) (hS _ _).symm
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hupdate :
        (fun k => D (Function.update (Fin.removeNth j x) i ⁅x i.castSucc, x j⁆ k)) =
          Function.update (Fin.removeNth j (fun k => D (x k))) i ⁅D (x i.castSucc), D (x j)⁆ := by
      funext k
      rw [Function.apply_update (fun _ => D), D.map_lie]
      rfl
    rw [hupdate]

private theorem differential_eq_zero_of_distinct_twists
    {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (D : L →ₗ⁅ℂ⁆ L) (S : Module.End ℂ V)
    (hcov : ∀ (k : K) (X : L) (v : V), ρ k (π X v) = π (P.ad k X) (ρ k v))
    (hS : ∀ X v, S (π (D X) v) = π X (S v))
    (t : ℕ → ℂ) (ht : ∀ q, t q ≠ t (q + 1))
    (hscalar : ∀ q (c : P.cochains ρ π q) (x : Fin q → L),
      S (c.val (fun i => D (x i))) = t q • c.val x)
    (q : ℕ) (c : P.cochains ρ π q) : chevalleyEilenbergDifferential π q c.val = 0 := by
  let d := P.differentialToCocycles ρ π hcov q c
  let dc : P.cochains ρ π (q + 1) := ⟨d.val, d.property.1⟩
  have hdc (x : Fin (q + 1) → L) : dc.val x = chevalleyEilenbergDifferential π q c.val x :=
    chevalleyEilenbergD_apply π q c.val x
  have htw : S.compAlternatingMap (c.val.compLinearMap D.toLinearMap) = t q • c.val :=
    AlternatingMap.ext (hscalar q c)
  funext x
  have hd :
      t q • chevalleyEilenbergDifferential π q c.val x =
        t (q + 1) • chevalleyEilenbergDifferential π q c.val x := calc
    _ = chevalleyEilenbergDifferential π q (t q • c.val) x := by
      rw [map_smul]
      rfl
    _ = S (chevalleyEilenbergDifferential π q c.val (fun i => D (x i))) := by
      rw [← htw, twistedDifferential_apply π D S hS]
    _ = _ := by
      have h := hscalar (q + 1) dc x
      rwa [hdc, hdc] at h
  have hz : (t q - t (q + 1)) • chevalleyEilenbergDifferential π q c.val x = 0 := by
    rw [sub_smul, hd, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ht q))

private def cohomologyEquivCochainsOfZero
    {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hzero : ∀ q (c : P.cochains ρ π q), chevalleyEilenbergDifferential π q c.val = 0)
    (q : ℕ) : P.cohomology ρ π q ≃ₗ[ℂ] P.cochains ρ π q := by
  have hcycles : P.cocycles ρ π q = P.cochains ρ π q := by
    refine le_antisymm inf_le_left (le_inf le_rfl ?_)
    exact fun c hc => LinearMap.mem_ker.mpr (hzero q ⟨c, hc⟩)
  have hboundaries : P.coboundaries ρ π q = ⊥ := by
    cases q with
    | zero => rfl
    | succ q =>
        refine le_antisymm (fun z hz => ?_) bot_le
        obtain ⟨c, hc, hcz⟩ := hz
        apply (Submodule.mem_bot ℂ).mpr
        apply Subtype.ext
        exact AlternatingMap.ext fun x => (congrFun hcz x).symm.trans (congrFun (hzero q ⟨c, hc⟩) x)
  exact ((P.coboundaries ρ π q).quotEquivOfEqBot hboundaries).trans
    (LinearEquiv.ofEq _ _ hcycles)

private lemma finiteDimensional_finrank_of_submoduleDual {V H : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup H] [Module ℂ H]
    (E : Submodule ℂ V) (L : H ≃ₗ[ℂ] Module.Dual ℂ E) :
    FiniteDimensional ℂ H ∧ Module.finrank ℂ H = Module.finrank ℂ E :=
  ⟨FiniteDimensional.of_injective L.toLinearMap L.injective,
    L.finrank_eq.trans (Subspace.dual_finrank_eq (K := ℂ) (V := E))⟩

set_option maxHeartbeats 3000000 in
/-- The principal-series Cartan twist acts on each cochain degree by a common coefficient
sign times the sign from the tangent exterior power. The consecutive signs force the
relative differential to vanish. -/
theorem complexPrincipalSeriesTwistedCohomology.{w} :
    ComplexPrincipalSeriesTwistedCohomologyStatement.{w} := by
  intro n κ hκ χ _ hχ R hR hdag eK eL heK heL
  dsimp only
  intro D hD W _ _ _ ρF dF hF ξ hi hw hdF I A hI hA hIK hAK hIL hAL
  let ds := List.ofFn χ
  let M := kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
  let ρ := (complexStandardRep n ds).comp eK.toMonoidHom
  let π := (complexStandardLie n ds).comp eL.toLieHom
  let P := R.harishChandraPair
  let ρ' := Representation.tprod ρ ρF
  let π' := lieTensorRepresentation π dF
  let C (q : ℕ) := P.cochains ρ' π' q
  let S := TensorProduct.map I A
  let Q := R.complexLieAlgebra ⧸ P.kAlgebra.toSubmodule
  let p := P.kAlgebra.toSubmodule.mkQ
  let r := n * (n - 1) / 2
  obtain ⟨e, _, heK', heD⟩ := complexMatrixTangentQuotient n R hR hdag eL heL
  let : FiniteDimensional ℂ Q := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hcK := (complexCompactTangentComparison n R hR eK heK).2.1
  let V (q : ℕ) := (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W
  let η (q : ℕ) : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) (V q) :=
    principalSource R eK ρF q
  let μ := ∑ i, (χ i).weight * κ i
  let α (q : ℕ) (t : Circle) : Module.End ℂ (V q) :=
    η q (diagonalPhase n (compactDiagonalCircle κ t))
  let E (q : ℕ) : Submodule ℂ (V q) :=
    circleWeightSpace (V := V q) (α q) μ
  let U (q : ℕ) := (η q).IntertwiningMap (complexStandardRep n ds)
  have hη (q : ℕ) (ℓ : Module.Dual ℂ (V q)) (x : V q) : Continuous fun k => ℓ (η q k x) :=
    principalSource_continuous R eK heK hcK e heK' ρF hF.2.1 q x ℓ
  obtain ⟨f, hf, hfline, htop⟩ := principalSource_topWeight κ hκ χ hχ R hR eK heK e heK'
    ρF dF hF ξ hi hw hdF
  have hr : 0 < Module.finrank ℂ (E r) := by
    have h := (htop r).2.1
    change Module.finrank ℂ (E r) = (if r ≤ r then n.choose (r - r) else 0) at h
    rw [ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right] at h
    exact h.symm ▸ Nat.zero_lt_one
  let I' : (complexStandardRep n ds).IntertwiningMap (complexStandardRep n ds) :=
    { toLinearMap := I
      isIntertwining' := fun k => LinearMap.ext fun x => by
        have h := hIK (eK.symm k) x
        change I (complexStandardRep n ds (eK (eK.symm k)) x) =
          complexStandardRep n ds (eK (eK.symm k)) (I x) at h
        rw [eK.apply_symm_apply] at h
        exact h }
  have hbound (q : ℕ) (k : ℤ) (hk : μ < k) : circleWeightSpace (V := V q) (α q) k = ⊥ :=
    (htop q).2.2.2 k hk
  have hphase (q : ℕ) (z : Fin n → Circle) (x : V q) (hx : x ∈ E q) :
      η q (diagonalPhase n z) x = phaseCharacter (fun i => (χ i).weight) z • x :=
    (htop q).2.2.1 z x hx
  obtain ⟨s, hs, hsT⟩ := @principalIntertwiner_family_twistSign n χ V
    (fun q => inferInstanceAs (AddCommGroup (V q))) (fun q => inferInstanceAs (Module ℂ (V q)))
    (fun q => inferInstanceAs (FiniteDimensional ℂ (V q))) η hη κ hκ I' hI hbound hphase r hr
  let β (t : Circle) : Module.End ℂ (Module.Dual ℂ W) :=
    ρF.dual (eK.symm (diagonalPhase n (compactDiagonalCircle κ t)))
  let μF := ∑ i, (2 * baseChangeWeight κ false i) * κ i
  obtain ⟨b, hb, hbF⟩ := dual_top_twistSign β A hA
    (fun t => dual_commutes_of_commutes ρF A hAK (eK.symm (diagonalPhase n (compactDiagonalCircle κ t))))
    μF f hf hfline
  let B (q : ℕ) : (η q).IntertwiningMap (η q) := principalSourceCoefficientEnd R eK ρF q A hAK
  have hB (q : ℕ) (x : V q) (hx : x ∈ E q) : B q x = b • x := by
    have hx' := (congrArg (fun T : Submodule ℂ (V q) => x ∈ T) (htop q).1).mp hx
    change TensorProduct.map LinearMap.id A.dualMap x = _
    simpa only [one_mul] using
      tensorMap_smul_of_mem_map LinearMap.id A.dualMap _ f 1 b hx'
        (fun y _ => by rw [LinearMap.id_apply, one_smul]) hbF
  let F (q : ℕ) : U q ≃ₗ[ℂ] Module.Dual ℂ (E q) :=
    @principalIntertwiners_topDualEquiv n χ (V q) (inferInstanceAs (AddCommGroup (V q)))
      (inferInstanceAs (Module ℂ (V q))) (inferInstanceAs (FiniteDimensional ℂ (V q)))
      (η q) (hη q) κ (hphase q)
  let ev := kFiniteEval (complexStandardModule n ds) 1
  have hTB (q : ℕ) (T : U q) : I'.comp (T.comp (B q)) = (s * b) • T := by
    apply (F q).injective
    apply LinearMap.ext
    intro x
    change ev (I (T (B q x.val))) = ev ((s * b) • T x.val)
    rw [hB q x.val x.property]
    simp only [map_smul, show I (T x.val) = s • T x.val from hsT q T x.val x.property,
      smul_smul, mul_comm b s]
  let G (q : ℕ) : C q ≃ₗ[ℂ] U q :=
    principalCochainsEquiv R eK eL ds ρF dF hR heK heL hF q
  let t (q : ℕ) : ℂ := s * b * (-1 : ℂ) ^ q
  have hscalar (q : ℕ) (c : C q) (x : Fin q → R.complexLieAlgebra) :
      S (c.val (fun i => D (x i))) = t q • c.val x := by
    let T := (G q).toFun c
    let wedge := exteriorPower.ιMulti ℂ q (M := Q)
    let ct := coefficientContraction M W
    have evalT (y : Fin q → R.complexLieAlgebra) (g : Module.Dual ℂ W) :
        T.toLinearMap (wedge (fun i => p (y i)) ⊗ₜ[ℂ] g) = ct (c.val y) g :=
      principalCochainsEquiv_apply_wedge_tmul R eK eL ds ρF dF hR heK heL hF q c y g
    have hcoef : S (c.val x) = (s * b) • c.val x := by
      apply ct.injective
      apply LinearMap.ext
      intro g
      change coefficientContraction M W (TensorProduct.map I A (c.val x)) g =
        ct ((s * b) • c.val x) g
      rw [coefficientContraction_map, map_smul, LinearMap.smul_apply]
      have h := congrArg (fun J : U q => J.toLinearMap (wedge (fun i => p (x i)) ⊗ₜ[ℂ] g)) (hTB q T)
      change I (T.toLinearMap (TensorProduct.map LinearMap.id A.dualMap
          (wedge (fun i => p (x i)) ⊗ₜ[ℂ] g))) =
        (s * b) • T.toLinearMap (wedge (fun i => p (x i)) ⊗ₜ[ℂ] g) at h
      simpa only [TensorProduct.map_tmul, LinearMap.id_apply, evalT] using h
    have hwedge : wedge (fun i => p (D (x i))) = (-1 : ℂ) ^ q • wedge (fun i => p (x i)) := by
      have hp (i : Fin q) : p (D (x i)) = (-1 : ℂ) • p (x i) := by
        rw [neg_one_smul]
        exact tangentMap_cartan R hdag e heD D hD (x i)
      simp only [hp, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpre : c.val (fun i => D (x i)) = (-1 : ℂ) ^ q • c.val x := by
      apply ct.injective
      apply LinearMap.ext
      intro g
      rw [map_smul, LinearMap.smul_apply, ← evalT (fun i => D (x i)) g, ← evalT x g, hwedge]
      exact T.toLinearMap.map_smul ((-1 : ℂ) ^ q) (wedge (fun i => p (x i)) ⊗ₜ[ℂ] g)
    calc
      _ = (-1 : ℂ) ^ q • S (c.val x) :=
        (congrArg S hpre).trans (S.map_smul ((-1 : ℂ) ^ q) (c.val x))
      _ = ((-1 : ℂ) ^ q * (s * b)) • c.val x := by rw [hcoef, smul_smul]
      _ = t q • c.val x := congrArg (· • c.val x) (mul_comm _ _)
  have hS (X : R.complexLieAlgebra) (v : M ⊗[ℂ] W) :
      S (π' (D X) v) = π' X (S v) := by
    have hI_X (v : M) : I (π (D X) v) = π X (I v) := hIL X v
    induction v using TensorProduct.inductionOn with
    | tmul v w =>
        simp only [S, π', lieTensorRepresentation_tmul, map_add, TensorProduct.map_tmul, hI_X, hAL]
    | add v w hv hw => simp only [map_add, hv, hw]
  have hs₀ : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  have hb₀ : b ≠ 0 := by rcases hb with h | h <;> simp [h]
  have ht₀ (q : ℕ) : t q ≠ 0 := mul_ne_zero (mul_ne_zero hs₀ hb₀) (pow_ne_zero _ (by norm_num))
  have ht (q : ℕ) : t q ≠ t (q + 1) := by
    rw [show t (q + 1) = -t q by simp [t, pow_succ]]
    intro heq
    have hz : (2 : ℂ) * t q = 0 := by linear_combination heq
    exact ht₀ q ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hcov := principalTensor_covariance R eK eL ds ρF dF hR heK heL hF
  have hzero := @differential_eq_zero_of_distinct_twists R.maximalCompact R.complexLieAlgebra (M ⊗[ℂ] W)
    (inferInstanceAs (Group R.maximalCompact)) (inferInstanceAs (LieRing R.complexLieAlgebra))
    (inferInstanceAs (LieAlgebra ℂ R.complexLieAlgebra)) (inferInstanceAs (AddCommGroup (M ⊗[ℂ] W)))
    (inferInstanceAs (Module ℂ (M ⊗[ℂ] W))) P ρ' π' D S hcov hS t ht hscalar
  let H (q : ℕ) := P.cohomology (V := M ⊗[ℂ] W) ρ' π' q
  let LC (q : ℕ) :=
    @cohomologyEquivCochainsOfZero R.maximalCompact R.complexLieAlgebra (M ⊗[ℂ] W)
      (inferInstanceAs (Group R.maximalCompact)) (inferInstanceAs (LieRing R.complexLieAlgebra))
      (inferInstanceAs (LieAlgebra ℂ R.complexLieAlgebra)) (inferInstanceAs (AddCommGroup (M ⊗[ℂ] W)))
      (inferInstanceAs (Module ℂ (M ⊗[ℂ] W))) P ρ' π' hzero q
  let L (q : ℕ) : H q ≃ₗ[ℂ] Module.Dual ℂ (E q) :=
    (LC q).trans ((G q).trans (F q))
  let ε := t r
  refine ⟨ε, ?_, ?_⟩
  · apply sq_eq_one_iff.mp
    have hs₂ : s ^ 2 = 1 := sq_eq_one_iff.mpr hs
    have hb₂ : b ^ 2 = 1 := sq_eq_one_iff.mpr hb
    have hp₂ : ((-1 : ℂ) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    change (s * b * (-1 : ℂ) ^ r) ^ 2 = 1
    rw [mul_pow, mul_pow, hs₂, hb₂, hp₂, one_mul, one_mul]
  · intro q
    obtain ⟨hfinite, hdimE⟩ := @finiteDimensional_finrank_of_submoduleDual (V q) (H q)
      (inferInstanceAs (AddCommGroup (V q))) (inferInstanceAs (Module ℂ (V q)))
      (inferInstanceAs (FiniteDimensional ℂ (V q))) (inferInstanceAs (AddCommGroup (H q)))
      (inferInstanceAs (Module ℂ (H q))) (E q) (L q)
    let : FiniteDimensional ℂ (H q) := hfinite
    have hdim : Module.finrank ℂ (H q) = if r ≤ q then n.choose (q - r) else 0 :=
      hdimE.trans (htop q).2.1
    have hsub (hq : q < r) : Subsingleton (H q) := by
      exact Module.finrank_zero_iff.mp (hdim.trans (ite_eq_right hq.not_ge))
    refine ⟨hsub, ?_, ?_⟩
    · intro hqr
      refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
      rw [hdim, ite_eq_left hqr, exteriorPower.finrank_eq, Module.finrank_fin_fun]
    · intro c c' hc
      by_cases hlt : q < r
      · let := hsub hlt
        exact Subsingleton.elim _ _
      · have htq : ε * (-1 : ℂ) ^ (q - r) = t q := by
          change (s * b * (-1 : ℂ) ^ r) * (-1 : ℂ) ^ (q - r) = s * b * (-1 : ℂ) ^ q
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_not_gt hlt)]
        have hc' : c' = t q • c := by
          apply Subtype.ext
          apply AlternatingMap.ext
          intro x
          exact (congrArg (fun f : R.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] M ⊗[ℂ] W => f x) hc).trans
            (hscalar q ⟨c.val, c.property.1⟩ x)
        rw [htq, hc']
        rfl

end Langlands.RealReductive
