import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.UnitConjugation.CartanCompactParameters
import Langlands.HarmonicAnalysis.UnitConjugation.CartanOrbitalMajorant
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalConvergence

/-! # Extending normalized Cartan bounds across the center -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function IdempotentCentralizer MeasureTheory QuotientIntegration Set
open LinearHaarScaling.Internal (absE)

universe u v

/-- Bounds on compact parts of the center-orthogonal slice of a regular
Cartan extend to every regular parameter of that Cartan. -/
def CartanBoundFromCenterOrthogonalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A],
    ∀ x ∈ regularSet F A,
      let C := Subalgebra.centralizer F ({x} : Set A)
      let H := conjugationCentralizer x
      ∀ (hC : ∀ c d : C, c * d = d * c)
        [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        (ν : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts ν],
      let normOrb (f : SchwartzBruhat A) (y : C) :=
        Real.sqrt (absE (adjointEta F (y : A))).toReal *
          ‖∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν‖
      (∀ (f : SchwartzBruhat A) (K : Set C), IsCompact K →
        ∃ b : ℝ, 0 ≤ b ∧ ∀ y ∈ K, (y : A) ∈ regularSet F A →
          (y : A) ∈ centerOrthogonal F A → normOrb f y ≤ b) →
      ∀ f : SchwartzBruhat A, ∃ b : ℝ, 0 ≤ b ∧
        ∀ y : C, (y : A) ∈ regularSet F A → normOrb f y ≤ b

set_option maxHeartbeats 950000 in
theorem cartanBoundFromCenterOrthogonal :
    CartanBoundFromCenterOrthogonalStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ x hx C H hC _ _ ν _ normOrb hOrth f
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  let : IsReduced C := (regularCentralizerStructure F A x hx).2.2.2
  obtain ⟨K, hK, hParam⟩ :=
    exists_compact_cartanParameters F C hC (tsupport (f : A → ℂ)) f.hasCompactSupport
  let split : C → centerSubmodule F A × centerOrthogonal F A :=
    (centerDecomposition F A).symm ∘ Subtype.val
  have hSplit : Continuous split :=
    (centerDecomposition F A).symm.continuous.comp continuous_subtype_val
  let z (y : C) := (split y).1
  let v (y : C) := (split y).2
  have hzComm (y : C) (a : A) : a * (z y : A) = (z y : A) * a :=
    (Subalgebra.mem_center_iff (R := F)).mp (z y).property a
  have hySplit (y : C) : (y : A) = (v y : A) + (z y : A) := by
    rw [add_comm]
    exact (centerDecomposition_symm_add (F := F) (A := A) (y : A)).symm
  let vC (y : C) : C := ⟨v y, by
    rw [eq_sub_of_add_eq (hySplit y).symm]
    exact C.sub_mem y.property ((mem_centralizer_singleton_iff F).2 (hzComm y x))⟩
  have hvC : Continuous vC := (continuous_subtype_val.comp hSplit.snd).subtype_mk _
  let P := vC '' K
  have hP : IsCompact P := hK.image hvC
  let Z := (fun y : C => (z y : A)) '' K
  have hZ : IsCompact Z := hK.image (continuous_subtype_val.comp hSplit.fst)
  let L₀ := (fun p : A × A => p.1 - p.2) '' (tsupport (f : A → ℂ) ×ˢ Z)
  have hL₀ : IsCompact L₀ := (f.hasCompactSupport.prod hZ).image
    (continuous_fst.sub continuous_snd)
  obtain ⟨L, hLc, hLo, hL⟩ := CompactOpenExhaustion.exists_superset L₀ hL₀
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  let m : SchwartzBruhat A := (D : ℂ) • Hecke.TestFunction.characteristic ⟨hLc.isClosed, hLo⟩ hLc
  have hm (a : A) : m a = (D : ℂ) * (L : Set A).indicator (fun _ => (1 : ℂ)) a := rfl
  have hmPos (a : A) : m a = (‖m a‖ : ℂ) := by
    by_cases ha : a ∈ (L : Set A)
    · rw [hm, indicator_of_mem ha, mul_one, Complex.norm_of_nonneg hD]
    · rw [hm, indicator_of_notMem ha, mul_zero, norm_zero, Complex.ofReal_zero]
  obtain ⟨b, hb, hBound⟩ := hOrth m P hP
  refine ⟨b, hb, fun y hy => ?_⟩
  let p := cartanOrbitalPoint F x hC
  by_cases hyK : y ∈ K
  · have hReg : (vC y : A) ∈ regularSet F A :=
      (add_central_mem_regularSet_iff (F := F) (hzComm y) (v y : A)).mp (hySplit y ▸ hy)
    have hDisc : adjointEta F (y : A) = adjointEta F (vC y : A) := by
      rw [hySplit y, adjointEta, adjointEta, adjointEndomorphism_add_central (F := F) (hzComm y)]
    have hPoints (q : LeftQuotient H) : p (q, y) = p (q, vC y) + (z y : A) := by
      induction q using Quotient.inductionOn with
      | h g =>
        change conjugationLinearEquiv F g⁻¹ (y : A) =
          conjugationLinearEquiv F g⁻¹ (v y : A) + (z y : A)
        rw [hySplit y, map_add]
        congr 1
        rw [conjugationLinearEquiv_apply, hzComm y, mul_assoc, Units.mul_inv, mul_one]
    have hDom (q : LeftQuotient H) : ‖f (p (q, y))‖ ≤ ‖m (p (q, vC y))‖ := by
      by_cases hq : f (p (q, y)) = 0
      · rw [hq, norm_zero]
        exact norm_nonneg _
      · have hqL : p (q, vC y) ∈ (L : Set A) := hL ⟨(p (q, y), z y),
          ⟨subset_tsupport _ hq, ⟨y, hyK, rfl⟩⟩, by rw [hPoints q]; exact add_sub_cancel_right _ _⟩
        rw [hm, indicator_of_mem hqL, mul_one, Complex.norm_of_nonneg hD]
        exact (hB _).trans (le_max_left _ _)
    have hTransport (J : Subgroup Aˣ) (hJ : J = conjugationCentralizer (vC y : A))
        [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
        (σ : Measure (LeftQuotient J)) [IsFiniteMeasureOnCompacts σ]
        (P' : LeftQuotient J → A)
        (hP' : ∀ g : Aˣ, P' (leftQuotientMap J g) =
          ((g⁻¹ : Aˣ) : A) * (vC y : A) * (g : A)) :
        Integrable (m ∘ P') σ := by
      subst J
      have hEq : P' = orbitalPoint (vC y : A) := by
        funext q
        induction q using Quotient.inductionOn with
        | h g => exact hP' g
      rw [hEq, ← orbitalIntegrand_eq_comp_orbitalPoint]
      exact regularOrbitalConvergence (F := F) (vC y : A) hReg σ m
    have hMi : Integrable (fun q : LeftQuotient H => m (p (q, vC y))) ν :=
      hTransport _ ((regularCartanNeighborhood F A x hx).2 (vC y) hReg).2.1.symm ν
        _ (fun g => cartanOrbitalPoint_mk F x hC g (vC y))
    have hMiPos : (∫ q, ‖m (p (q, vC y))‖ ∂ν) = ‖∫ q, m (p (q, vC y)) ∂ν‖ := by
      let u (q : LeftQuotient H) := ‖m (p (q, vC y))‖
      let s : ℝ := ∫ q, u q ∂ν
      have hu : 0 ≤ s := integral_nonneg fun _ => norm_nonneg _
      calc
        (∫ q, u q ∂ν) = ‖(s : ℂ)‖ := (Complex.norm_of_nonneg hu).symm
        _ = ‖∫ q, (u q : ℂ) ∂ν‖ := by rw [integral_complex_ofReal]
        _ = ‖∫ q, m (p (q, vC y)) ∂ν‖ := by
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun q => (hmPos _).symm)
    have hI : ‖∫ q, f (p (q, y)) ∂ν‖ ≤ ‖∫ q, m (p (q, vC y)) ∂ν‖ :=
      (norm_integral_le_of_norm_le hMi.norm (Filter.Eventually.of_forall hDom)).trans_eq hMiPos
    change Real.sqrt (absE (adjointEta F (y : A))).toReal * ‖∫ q, f (p (q, y)) ∂ν‖ ≤ b
    rw [hDisc]
    exact (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _)).trans <|
      hBound (vC y) ⟨y, hyK, rfl⟩ hReg (v y).property
  · have hZero (q : LeftQuotient H) : f (p (q, y)) = 0 := by
      induction q using Quotient.inductionOn with
      | h g =>
        by_contra hn
        apply hyK
        apply hParam y g⁻¹
        exact subset_tsupport _ hn
    change _ * ‖∫ q, f (p (q, y)) ∂ν‖ ≤ b
    simp only [hZero, integral_zero, norm_zero, mul_zero]
    exact hb

end Langlands.HarmonicAnalysis.UnitConjugation
