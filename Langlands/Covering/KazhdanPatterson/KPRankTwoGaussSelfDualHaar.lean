import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerGaussExpansionStatement
import Langlands.Global.AdelicAdditiveDualityProof
import Langlands.Global.Factors.HeckeFiniteEpsilon

/-! # Finite self-dual Haar measures for the Gauss expansion -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Global.HeckeFunctionalEquation
open KTheory (placeCompletion)
open GlobalClassFieldTheory.Reciprocity

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "F" v:arg => placeCompletion K (Sum.inl v)
local notation "O" v:arg => kpNumberFieldIntegralRings (K := K) (Sum.inl v)
local notation "T" v:arg => CompletionPadic.topologicalData v

private theorem kpAdeleSingle_eq_finiteInclusion (v : FinitePlace K) (x : F v) :
    kpAdeleSingle (.inl v) x = finiteAdditiveInclusion K v (finitePlaceCompletionRingEquiv v x) := by
  classical
  apply Prod.ext
  · funext w
    change RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x
      (.inr w) = 0
    rw [RestrictedProduct.single_eq_of_ne _ _ (by simp)]
  · apply RestrictedProduct.ext
    intro w
    change finitePlaceCompletionRingEquiv w
      (RestrictedProduct.single (kpNumberFieldIntegralRings (K := K)) (.inl v) x (.inl w)) =
        Pi.single (M := FiniteCompletion K) v (finitePlaceCompletionRingEquiv v x) w
    by_cases h : w = v
    · subst w
      rw [RestrictedProduct.single_eq_same, Pi.single_eq_same]
    · rw [RestrictedProduct.single_eq_of_ne _ _ (Sum.inl_injective.ne h), Pi.single_eq_of_ne h]
      exact (finitePlaceCompletionRingEquiv w).map_zero

private theorem exists_kpGaussSelfDualHaar_at (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (hdiag : ∀ a : K, ψ (diagonal K a) = 1) (hne : ψ ≠ 1)
    (v : FinitePlace K) :
    ∃ μ : @Measure (F v) (borel _),
      IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) μ ∧
        0 < (μ (O v : Set (F v))).toReal := by
  let ψA : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles K) := ⟨ψ, hψ, hne⟩
  obtain ⟨⟨E, hE⟩, _⟩ := adelicDuality K ψA hdiag
  have hv := finiteAdditiveRestriction_ne_one_of_pairing ψA E hE v
  let ψv := finiteAdditiveComponent ψA v hv
  obtain ⟨μ⟩ := nonempty_selfDualHaar_of_nontrivial_restriction ψA v hv
  let : MeasurableSpace (F v) := borel _
  let : BorelSpace (F v) := ⟨rfl⟩
  let : MeasurableSpace (FiniteCompletion K v) := borel _
  let : BorelSpace (FiniteCompletion K v) := ⟨rfl⟩
  let ν : Measure (FiniteCompletion K v) := μ.val.measure
  let : ν.IsAddHaarMeasure := μ.val.isAddHaar
  let e : F v ≃+* FiniteCompletion K v := finitePlaceCompletionRingEquiv v
  have he : Continuous (e : F v → FiniteCompletion K v) :=
    (finitePlaceCompletionContinuousMulEquiv v).continuous
  have he' : Continuous (e.symm : FiniteCompletion K v → F v) :=
    (finitePlaceCompletionContinuousMulEquiv v).symm.continuous
  let ee : F v ≃ᵐ FiniteCompletion K v :=
    ⟨e.toEquiv, he.measurable, he'.measurable⟩
  have hI (x : F v) : e x ∈ (T v).Integers ↔ x ∈ O v :=
    (mem_localIntegers_iff v (e x)).trans
      ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
        ((finitePlaceCompletion_mem_integers_iff_norm_le_one (NumberField.HeightOneSpectrum.adicAbv K v)
          (NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
            (mem_kpNumberFieldIntegralRings_iff_norm v x).symm))
  have hInt : ee.symm ⁻¹' (O v : Set (F v)) =
      LocalFactor.PadicAbelian.integerRing (T v) := by
    ext x
    change e.symm x ∈ O v ↔ x ∈ Set.range (fun y : (T v).Integers => (y : FiniteCompletion K v))
    rw [← hI, e.apply_symm_apply]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.prop⟩
  have hDual : ee.symm ⁻¹' {x : F v | ∀ y ∈ O v, ψ (kpAdeleSingle (.inl v) (x * y)) = 1} =
      ((T v).additiveLattice ((T v).additiveConductor ψv) : Set (FiniteCompletion K v)) := by
    ext x
    change (∀ y ∈ O v, ψ (kpAdeleSingle (.inl v) (e.symm x * y)) = 1) ↔ _
    refine Iff.trans ?_ ((T v).integer_annihilator_iff_mem_additiveLattice ψv x)
    constructor
    · intro hx y
      have h := hx (e.symm (y : FiniteCompletion K v)) ((hI _).mp (by
        rw [e.apply_symm_apply]
        exact y.prop))
      rw [kpAdeleSingle_eq_finiteInclusion] at h
      change ψ (finiteAdditiveInclusion K v (e (e.symm x * e.symm (y : FiniteCompletion K v)))) = 1 at h
      rw [e.map_mul, e.apply_symm_apply, e.apply_symm_apply, mul_comm] at h
      exact h
    · intro hx y hy
      have h := hx ⟨e y, (hI y).mpr hy⟩
      rw [kpAdeleSingle_eq_finiteInclusion]
      change ψ (finiteAdditiveInclusion K v (e (e.symm x * y))) = 1
      rw [e.map_mul, e.apply_symm_apply, mul_comm]
      exact h
  have hzero := LocalFactor.PadicAbelian.integerRing_eq_lattice_zero (T v)
  have hmass := Hecke.measure_additiveLattice_mul_measure_dual (T v) ψv μ 0
  change (ν ((T v).additiveLattice 0 : Set (FiniteCompletion K v))).toReal *
    (ν ((T v).additiveLattice ((T v).additiveConductor ψv - 0) :
      Set (FiniteCompletion K v))).toReal = 1 at hmass
  rw [sub_zero, ← hzero] at hmass
  refine ⟨ν.map ee.symm, ⟨?_, ?_⟩, ?_⟩
  · exact e.symm.toAddEquiv.isAddHaarMeasure_map ν he' he
  · change (ν.map ee.symm) (O v : Set (F v)) *
        (ν.map ee.symm) {x : F v | ∀ y ∈ O v,
          ψ (kpAdeleSingle (.inl v) (x * y)) = 1} = 1
    rw [ee.symm.measurableEmbedding.map_apply, ee.symm.measurableEmbedding.map_apply, hInt, hDual]
    apply (ENNReal.toReal_eq_toReal_iff' ?_ ENNReal.one_ne_top).mp
    · simpa only [ENNReal.toReal_mul, ENNReal.toReal_one] using hmass
    · rw [hzero]
      exact ENNReal.mul_ne_top ((T v).isCompact_additiveLattice 0).measure_ne_top
        ((T v).isCompact_additiveLattice ((T v).additiveConductor ψv)).measure_ne_top
  · rw [ee.symm.measurableEmbedding.map_apply, hInt, Hecke.selfDualHaar_integerRing,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_pos_of_pos (LocalFactor.PadicAbelian.residueCardinality_pos' (T v)) _

/-- The product of the integer-ring masses at the finite places of the level. -/
def kpGaussFiniteIntegerMass (S : Finset (FinitePlace K))
    (μ : ∀ v : FinitePlace K, @Measure (F v) (borel _)) : ℝ :=
  ∏ v ∈ S, (μ v (O v : Set (F v))).toReal

/-- An admissible Gauss character has self-dual finite Haar measures with positive
integer-ring masses, hence a positive product at the places of the level. -/
theorem exists_kpGaussSelfDualHaar (ψ : AddChar (Adeles K) Circle) (S : Finset (FinitePlace K))
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) :
    ∃ μ : ∀ v : FinitePlace K, @Measure (F v) (borel _),
      (∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v)) ∧
        0 < kpGaussFiniteIntegerMass S μ := by
  have hne : ψ ≠ 1 := by
    intro h
    obtain ⟨x, hx⟩ := hψ.2.2.1
    exact hx (congrArg (fun θ : AddChar (Adeles K) Circle => θ x) h)
  choose μ hμ hmass using exists_kpGaussSelfDualHaar_at ψ hψ.1 hψ.2.1 hne
  exact ⟨μ, hμ, Finset.prod_pos fun v _ => hmass v⟩

end Langlands.KazhdanPatterson
