import Langlands.Shimura.PEL.HarrisNormOneHarishChandraRegular
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation

/-! # The norm-one regular set in Harris matrix coordinates -/

noncomputable section

open Algebra Function Matrix NumberField Polynomial
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis.UnitConjugation
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace
private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C

private theorem nodup_of_minimum_adjointMultiplicity (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : (adjointEndomorphism ℂ X).charpoly.natTrailingDegree ≤ n) : X.charpoly.roots.Nodup := by
  classical
  obtain ⟨a, φ, ha, hφ⟩ := (matrixAdjointMultiplicity ℂ (Fin n) X).2
    (by simpa only [Fintype.card_fin] using hX)
  have hzero : aeval (diagonal a) X.charpoly = 0 := by
    rw [← hφ, aeval_algHom_apply, aeval_self_charpoly, map_zero]
  have hroot (i : Fin n) : a i ∈ X.charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (charpoly_monic X).ne_zero]
    have h : diagonalAlgHom (n := Fin n) ℂ (aeval a X.charpoly) = 0 := by
      rw [← aeval_algHom_apply, diagonalAlgHom_apply, hzero]
    have hentry : aeval a X.charpoly i = 0 := by
      simpa only [diagonalAlgHom_apply, diagonal_apply_eq, Matrix.zero_apply] using
        congrArg (fun m : Matrix (Fin n) (Fin n) ℂ => m i i) h
    rw [aeval_pi_apply₂] at hentry
    exact hentry
  let roots (i : Fin n) : X.charpoly.roots.toFinset := ⟨a i, hroot i⟩
  have hcard := Fintype.card_le_of_injective roots (fun i j h => ha (congrArg Subtype.val h))
  rw [Fintype.card_fin, Fintype.card_coe] at hcard
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  apply le_antisymm (Multiset.toFinset_card_le _)
  have hdegree : X.charpoly.natDegree = n := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  exact (X.charpoly.card_roots'.trans_eq hdegree).trans hcard

/-- In the presence of a regular semisimple norm-one point, the points of minimal
generalized adjoint fixed dimension are exactly those with simple matrix spectra. -/
def HarrisNormOneHarishChandraRegularityStatement : Prop :=
  (∃ a : G₁, IsRegularSemisimple D C a.val) →
    ∀ x : G₁, IsHarishChandraRegular I₁ x ↔ IsRegularSemisimple D C x.val

theorem harrisNormOneHarishChandraRegularity :
    HarrisNormOneHarishChandraRegularityStatement D C := by
  classical
  rintro ⟨a, ha⟩ x
  constructor
  · intro hx
    have hmin := hx a
    rw [adjointGeneralizedFixedDimension_normOne D C, adjointGeneralizedFixedDimension_normOne D C,
      ← normalized_normOne D a, natTrailingDegree_adjoint_normalized D C ha,
      (regularMatrixProduct ℂ M I (fun _ => n) AlgEquiv.refl).1,
      adjointZeroMultiplicity_pi] at hmin
    let m (τ : I) := (adjointEndomorphism ℂ (normOneMatrixRealization D C x τ)).charpoly.natTrailingDegree
    have hn (τ : I) : n ≤ m τ := by
      simpa only [Fintype.card_fin] using
        (matrixAdjointMultiplicity ℂ (Fin n) (normOneMatrixRealization D C x τ)).1
    intro τ
    apply nodup_of_minimum_adjointMultiplicity
    change m τ ≤ n
    by_contra! hτ
    have hlt : (∑ η : I, n) < ∑ η : I, m η :=
      Finset.sum_lt_sum (fun η _ => hn η) ⟨τ, Finset.mem_univ _, hτ⟩
    exact (not_lt_of_ge hmin) hlt
  · intro hx
    simpa only [normalized_normOne D x] using isHarishChandraRegular_normalized D C hx

end Langlands.Shimura.KottwitzReal
