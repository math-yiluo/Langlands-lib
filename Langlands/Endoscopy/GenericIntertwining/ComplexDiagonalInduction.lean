import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalTemperedParameter
import Langlands.Representation.RealReductive.VoganInducingPrincipalSeries
import Langlands.Representation.RealReductive.CentralAdjoint
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.ParabolicIwasawa
import Langlands.Representation.RealReductive.InducedCartanCharacterStatement
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Analysis.OperatorTraceFiniteCompression
import Mathlib.Algebra.Lie.CartanExists

/-! # Character lines and the inducing term for a diagonal Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open Langlands.RealReductive Langlands.LinearLieGroup MeasureTheory
open Langlands.Analysis.OperatorIdeals
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

section Commutative

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

private theorem commute_lie (hc : ∀ x y : G, Commute x y) (X Y : R.lieAlgebra) :
    Commute (X : A) (Y : A) := by
  have h (t : ℝ) : (R.toUnits (R.exp (t • X)) : A) * (Y : A) =
      (Y : A) * (R.toUnits (R.exp (t • X)) : A) := by
    apply ((R.adjoint_eq_self_iff_commute _ _).mp _).eq
    rw [R.adjoint_eq_one_of_mem_center (Subgroup.mem_center_iff.mpr (fun z => (hc z _).eq))]
    rfl
  have hd := R.hasDerivAt_toUnits_exp_smul X
  have hl := hd.mul_const (Y : A)
  rw [funext h] at hl
  exact hl.unique (hd.const_mul (Y : A))

/-- Commutativity of the Levi forces maximality of the split part. -/
theorem isMinimal_of_commute (hc : ∀ x y : P.leviSubgroup, Commute x y) : P.IsMinimal := by
  intro X hX hd hx
  refine P.mem_splitPart X hX hd fun Y hY hy => ?_
  exact (commute_lie (R := P.leviGroup) hc
    ⟨X, P.mem_leviGroup_lieAlgebra.mpr ⟨hX, fun H hh => (hx H hh).symm⟩⟩
    ⟨Y, P.mem_leviGroup_lieAlgebra.mpr ⟨hY, fun H hh => (hy H hh).symm⟩⟩).eq

private theorem cuspidal_of_minimal (hp : P.IsMinimal) : P.IsCuspidal := by
  obtain ⟨X, hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ)
    (L := P.zeroLeviLieAlgebra)
  refine ⟨LieSubalgebra.engel ℝ X, hX, fun Y _ => ?_⟩
  apply R.mem_realKAlgebra.mpr
  apply R.dagger_eq_neg_of_mem_compactLieAlgebra
  have hy := P.mem_zeroLevi_lieAlgebra.mpr ⟨Y.val.2, Y.2⟩
  change (Y.val : A) ∈ lieSubmodule R.compactToUnits.range R.isClosed_compactToUnits_range
  rw [mem_lieSubmodule]
  intro t
  obtain ⟨g, hg⟩ := (mem_lieSubmodule P.zeroLevi.isClosed_range).mp hy t
  exact ⟨⟨g, P.mem_maximalCompact_of_mem_zeroLeviSubgroup hp g.2⟩, hg⟩

variable (χ : P.zeroLeviSubgroup →* ℂˣ) (hχ : Continuous χ)

/-- A continuous character of the zero Levi of a commutative Levi gives basic data. -/
theorem isBasicData_ofCharacter (hc : ∀ x y : P.leviSubgroup, Commute x y)
    (ν : P.ComplexDual) : P.IsBasicData (HilbertRepresentation.ofCharacter χ hχ) ν := by
  have hp := isMinimal_of_commute P hc
  let := P.compactSpace_zeroLeviSubgroup hp
  let : CompactSpace P.zeroLevi.zeroGroup :=
    isCompact_iff_compactSpace.mp (P.zeroLevi.isClosed_zeroGroup.isCompact)
  let := borel P.zeroLevi.zeroGroup
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let δ := HilbertRepresentation.ofCharacter χ hχ
  let : FiniteDimensional ℂ δ.Space := inferInstanceAs (FiniteDimensional ℂ ℂ)
  refine ⟨cuspidal_of_minimal P hp, Or.inl ⟨HilbertRepresentation.isIrreducible_ofCharacter χ hχ,
    ?_, ‹MeasurableSpace _›, ‹BorelSpace _›, Measure.haar, inferInstance,
    fun g => HilbertRepresentation.isUnitary_ofCharacter χ hχ g, ?_⟩⟩
  · intro d τ _
    infer_instance
  · intro v _ w _
    exact (continuous_coefficient P.zeroLevi δ v w).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The trace of a character line is integration against the character. -/
theorem isRegularCharacterFunction_ofCharacter [MeasurableSpace P.zeroLevi.zeroGroup]
    [BorelSpace P.zeroLevi.zeroGroup] (μ : Measure P.zeroLevi.zeroGroup) [μ.IsHaarMeasure] :
    IsRegularCharacterFunction (R := P.zeroLevi) (HilbertRepresentation.ofCharacter χ hχ) 1 μ
      (fun g => (χ g : ℂ)) := by
  have hcont : Continuous fun g : P.zeroLevi.zeroGroup => (χ g : ℂ) :=
    Units.continuous_val.comp (hχ.comp continuous_subtype_val)
  have hint (f) (hf : f ∈ TestFunction P.zeroLevi 1) :
      Integrable (fun g : P.zeroLevi.zeroGroup => f g * (χ g : ℂ)) μ := by
    let := P.zeroLevi.expChartedSpace
    have hf' : Continuous f := hf.1.continuous
    exact ((hf'.comp continuous_subtype_val).mul hcont).integrable_of_hasCompactSupport
      (hf.2.1.mul_right)
  refine ⟨hcont.continuousOn, hint, fun f hf => ?_⟩
  let T : ℂ →L[ℂ] ℂ :=
    (∫ g : P.zeroLevi.zeroGroup, f g * (χ g : ℂ) ∂μ) • ContinuousLinearMap.id ℂ ℂ
  refine ⟨T, isTraceClass_of_finiteDimensional T, ?_, ?_⟩
  · change operatorTrace T = _
    rw [operatorTrace_eq_sum_diagonal (OrthonormalBasis.singleton Unit ℂ)]
    simp [T, RCLike.inner_apply]
  · intro x
    change ℂ at x
    change Integrable (fun g : P.zeroLevi.zeroGroup => f g * ((χ g : ℂ) * x)) μ ∧
      T x = ∫ g : P.zeroLevi.zeroGroup, f g * ((χ g : ℂ) * x) ∂μ
    simp only [← mul_assoc, integral_mul_const]
    exact ⟨(hint f hf).mul_const x, rfl⟩

end Commutative

section Diagonal

variable {N n : ℕ} {H : Subgroup (GeneralLinear N ℂ)}

/-- A subgroup of diagonal matrices is commutative. -/
theorem commute_of_diagonal (L : Subgroup H)
    (hd : ∀ g ∈ L, ∀ x y : Fin N, x ≠ y →
      ((g : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x y = 0)
    (x y : L) : Commute x y := by
  refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
  by_cases hij : i = j
  · subst j
    exact (diag_mul_apply (hd _ x.2) (B := (y.val.val : Matrix (Fin N) (Fin N) ℂ)) i).trans
      ((mul_comm _ _).trans
        (diag_mul_apply (hd _ y.2) (B := (x.val.val : Matrix (Fin N) (Fin N) ℂ)) i).symm)
  · exact (hd _ (x * y).2 i j hij).trans (hd _ (y * x).2 i j hij).symm

private theorem character_real_exp (d : ComplexCharacterData) (z : ℂˣ) (t : ℝ)
    (hz : (z : ℂ) = Real.exp t) :
    (d.character z : ℂ) = Complex.exp (2 * d.exponent * (t : ℂ)) := by
  have ht : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  rw [d.character_eq, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
    div_self ht, one_zpow, one_mul, Complex.cpow_def_of_ne_zero ht,
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]

variable [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) ℂ)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) ℂ) H} (P : ParabolicPair R)
  (hd : ∀ g ∈ P.leviSubgroup, ∀ x y : Fin N, x ≠ y →
    ((g : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x y = 0)
  (hd₀ : ∀ g ∈ P.zeroLeviSubgroup, ∀ x y : Fin N, x ≠ y →
    ((g : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) x y = 0)
  (hR : R.toUnits = H.subtype)
  (hs : ∀ X : P.splitPart, Matrix.IsDiag (X : Matrix (Fin N) (Fin N) ℂ))
  (hi : ∀ (X : P.splitPart) i, ((X : Matrix (Fin N) (Fin N) ℂ) i i).im = 0)
  (r : Fin n → Fin N) (d : Fin n → ComplexCharacterData)

include hR hs hi in
private theorem splitPartExp_entry (X : P.splitPart) (i : Fin N) :
    (diagonalUnits P.leviSubgroup hd (P.splitPartExp X) i : ℂ) =
      Real.exp (((X : Matrix (Fin N) (Fin N) ℂ) i i).re) := by
  let t := fun j => ((X : Matrix (Fin N) (Fin N) ℂ) j j).re
  have hx : (X : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal fun j => (t j : ℂ) := by
    ext j k : 1
    by_cases h : j = k
    · subst k
      rw [Matrix.diagonal_apply_eq]
      exact Complex.ext rfl (hi X j)
    · rw [Matrix.diagonal_apply_ne _ h, hs X h]
  let := moduleNormedRing (Matrix (Fin N) (Fin N) ℂ)
  let := moduleNormedAlgebra (Matrix (Fin N) (Fin N) ℂ)
  let := moduleNormedRing_completeSpace (Matrix (Fin N) (Fin N) ℂ)
  change ((H.subtype (P.splitPartExp X : H)) : Matrix (Fin N) (Fin N) ℂ) i i =
    (Real.exp (t i) : ℂ)
  rw [← hR, P.coe_splitPartExp, R.coe_toUnits_exp]
  change NormedSpace.exp (X : Matrix (Fin N) (Fin N) ℂ) i i = _
  rw [hx, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ ℂ) (continuous_algebraMap _ _) _).symm

include hR hs hi in
private theorem product_splitPartExp (X : P.splitPart) :
    (torusProduct (dataCharacter d) r (diagonalUnits P.leviSubgroup hd (P.splitPartExp X)) : ℂ) =
      Complex.exp (exponentDual P r (fun i => 2 * (d i).exponent) X) := by
  change (((∏ i, (d i).character (diagonalUnits P.leviSubgroup hd (P.splitPartExp X) (r i))) :
    ℂˣ) : ℂ) = Complex.exp (∑ i, 2 * (d i).exponent *
        (X : Matrix (Fin N) (Fin N) ℂ) (r i) (r i))
  rw [Units.coe_prod, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [character_real_exp _ _ _ (splitPartExp_entry P hd hR hs hi X (r i))]
  exact congrArg (fun a : ℂ => Complex.exp (2 * (d i).exponent * a))
    (Complex.ext rfl (hi X (r i)).symm)

include hR hs hi in
/-- The inducing term on a diagonal Levi is the product of the characters on the full
entries, with a discriminant factor independent of the element. -/
theorem inducingCharacterTerm_diagonal (z : P.leviSubgroup) :
    P.inducingCharacterTerm
      (fun m => (torusProduct (dataCharacter d) r (diagonalUnits P.zeroLeviSubgroup hd₀ m) : ℂ))
      (exponentDual P r (fun i => 2 * (d i).exponent)) z =
    (Real.sqrt |P.leviGroup.weylDiscriminant 1| : ℂ) *
      (torusProduct (dataCharacter d) r (diagonalUnits P.leviSubgroup hd z) : ℂ) := by
  have hz : z ∈ Subgroup.center P.leviSubgroup :=
    Subgroup.mem_center_iff.mpr fun x => (commute_of_diagonal _ hd x z).eq
  have hd1 := P.leviGroup.weylDiscriminant_mul_of_mem_center hz 1
  rw [mul_one] at hd1
  have hm : P.zeroLeviPart z ∈ P.zeroLevi.zeroGroup := by
    rw [P.zeroLevi_zeroGroup_eq_top]
    exact Subgroup.mem_top _
  have hp : diagonalUnits P.zeroLeviSubgroup hd₀ (P.zeroLeviPart z) *
      diagonalUnits P.leviSubgroup hd (P.splitPartExp (P.splitCoord z)) =
      diagonalUnits P.leviSubgroup hd z := by
    have hm' : diagonalUnits P.zeroLeviSubgroup hd₀ (P.zeroLeviPart z) =
        diagonalUnits P.leviSubgroup hd (z * (P.splitPartExp (P.splitCoord z))⁻¹) :=
      funext fun _ => Units.ext rfl
    rw [hm', ← map_mul, inv_mul_cancel_right]
  unfold ParabolicPair.inducingCharacterTerm
  erw [dite_eq_left hm]
  rw [hd1, mul_assoc, ← product_splitPartExp P hd hR hs hi r d]
  exact congrArg (fun t => (Real.sqrt |P.leviGroup.weylDiscriminant 1| : ℂ) * (t : ℂˣ).val)
    ((map_mul (torusProduct (dataCharacter d) r) _ _).symm.trans
      (congrArg (torusProduct (dataCharacter d) r) hp))

end Diagonal

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
