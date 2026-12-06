import Langlands.Analysis.Local.PolynomialZeroSet
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.UnitConjugation.CenterOrthogonalFourier
import Langlands.HarmonicAnalysis.UnitConjugation.ClopenDensityGluing
import Langlands.HarmonicAnalysis.UnitConjugation.CompactConjugationFourier
import Langlands.HarmonicAnalysis.UnitConjugation.DensityOffCentralNilpotentStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityStatement
import Langlands.LocalField.NonzeroParameter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Fourier stability in the dimension induction for orbital density -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter MeasureTheory MeasureTheory.Measure Module Set _root_.Topology
open Hecke.TestFunction (pullback)

universe u v

section Cutoffs

variable {F : Type u} [Field F] [TopologicalSpace F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]

private def projectedTracePairing : LinearMap.BilinForm F A :=
  let pr := (LinearMap.snd F (centerSubmodule F A) (centerOrthogonal F A)).comp
    (centerDecomposition F A).symm.toLinearMap
  (centerOrthogonalPairing F A).compl₁₂ pr pr

private theorem projectedTracePairing_self_ne_zero (hA : Subalgebra.center F A ≠ ⊤) :
    ∃ x : A, projectedTracePairing (F := F) x x ≠ 0 := by
  by_contra! h
  let B := centerOrthogonalPairing F A
  have hB (x : centerOrthogonal F A) : B x x = 0 := by
    have hx := h (x : A)
    simpa [projectedTracePairing, centerDecomposition_symm_of_mem, B] using hx
  have hzero (x y : centerOrthogonal F A) : B x y = 0 := by
    have he := hB (x + y)
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero,
      show B y x = B x y from centerOrthogonalPairing_isSymm.eq y x] at he
    apply (mul_eq_zero.mp ?_).resolve_left (two_ne_zero (α := F))
    rwa [two_mul]
  have hV (x : centerOrthogonal F A) : x = 0 :=
    centerOrthogonalPairing_nondegenerate.1 x (hzero x)
  apply hA
  apply top_unique
  intro x _
  rw [← centerDecomposition_symm_add (F := F) x, hV ((centerDecomposition F A).symm x).2]
  simp

private theorem projectedTracePairing_self_conj (g : Aˣ) (x : A) :
    projectedTracePairing (F := F) (conjugationHomeomorph g x) (conjugationHomeomorph g x) =
      projectedTracePairing (F := F) x x := by
  change centerOrthogonalPairing F A ((centerDecomposition F A).symm (_ * x * _)).2
      ((centerDecomposition F A).symm (_ * x * _)).2 = _
  rw [centerDecomposition_symm_conj]
  exact centerOrthogonalPairing_conj g _ _

private theorem projectedTracePairing_self_eq_zero {z x : A} (hz : z ∈ Subalgebra.center F A)
    (hx : IsNilpotent (x - z)) : projectedTracePairing (F := F) x x = 0 := by
  let y : centerOrthogonal F A := ⟨x - z, mem_centerOrthogonal_of_isNilpotent hx⟩
  have hEq := centerDecomposition_symm_apply_eq (F := F) ⟨z, hz⟩ y
    (show x = z + (x - z) by abel)
  change centerOrthogonalPairing F A ((centerDecomposition F A).symm x).2
    ((centerDecomposition F A).symm x).2 = 0
  rw [hEq, centerOrthogonalPairing_apply, traceFormPairing_apply]
  apply isNilpotent_iff_eq_zero.mp
  exact LinearMap.isNilpotent_trace_of_isNilpotent
    ((by simpa only [pow_two] using hx.pow_of_pos (n := 2) (by decide) :
      IsNilpotent (y.val * y.val)).map (Algebra.lmul F A))

private theorem continuous_projectedTracePairing_self [IsTopologicalRing F] :
    Continuous (fun x : A => projectedTracePairing (F := F) x x) := by
  let p : A → A := fun x => ((centerDecomposition F A).symm x).2.val
  have hp : Continuous p :=
    continuous_subtype_val.comp (centerDecomposition F A).symm.continuous.snd
  let tr := (LinearMap.trace F A).comp (Algebra.lmul F A).toLinearMap
  change Continuous (fun x => tr (p x * p x))
  exact (IsModuleTopology.continuous_of_linearMap tr).comp (hp.mul hp)

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace A] [BorelSpace A]

private theorem ae_projectedTracePairing_self_ne_zero
    (hA : Subalgebra.center F A ≠ ⊤) (μ : Measure A) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, projectedTracePairing (F := F) x x ≠ 0 := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : MeasurableSpace F := borel _
  let : BorelSpace F := ⟨rfl⟩
  let : (𝓝[≠] (0 : F)).NeBot := Langlands.LocalField.nhdsNE_zero_neBot F
  let b := Module.finBasis F A
  let e := finiteDimensionalCoordinates F A
  let B := projectedTracePairing (F := F) (A := A)
  let p : MvPolynomial (Fin (finrank F A)) F := ∑ i, ∑ j,
    MvPolynomial.C (B (b j) (b i)) * MvPolynomial.X i * MvPolynomial.X j
  have hEval (x : Fin (finrank F A) → F) : MvPolynomial.eval x p = B (e.symm x) (e.symm x) := by
    change MvPolynomial.eval x p = B (b.equivFun.symm x) (b.equivFun.symm x)
    simp only [p, _root_.map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Module.Basis.equivFun_symm_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hp : p ≠ 0 := by
    obtain ⟨x, hx⟩ := projectedTracePairing_self_ne_zero hA
    intro hp
    apply hx
    change B x x = 0
    rw [← e.symm_apply_apply x, ← hEval, hp, map_zero]
  let μF : Measure F := addHaar
  let ν : Measure (Fin (finrank F A) → F) := Measure.pi fun _ => μF
  let : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  let μ' := ν.map e.symm
  let : μ'.IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have hBcont : Continuous (fun x : A => B x x) :=
    continuous_projectedTracePairing_self
  have hM : MeasurableSet {x : A | B x x ≠ 0} :=
    (isOpen_compl_singleton.preimage hBcont).measurableSet
  have hAE : ∀ᵐ x ∂μ', B x x ≠ 0 := by
    apply (ae_map_iff e.symm.continuous.measurable.aemeasurable hM).mpr
    filter_upwards [Langlands.Analysis.ae_eval_ne_zero μF (finrank F A) p hp] with x hx
    exact hEval x ▸ hx
  have hScale : μ = addHaarScalarFactor μ μ' • μ' := isAddLeftInvariant_eq_smul μ μ'
  rw [hScale]
  exact (Measure.smul_absolutelyContinuous (μ := μ')
    (c := (addHaarScalarFactor μ μ' : ENNReal))).ae_le hAE

/-- A locally integrable distribution annihilates a class of tests if the class is stable
under invariant clopen cutoffs and annihilation holds away from the central nilpotent translates. -/
theorem annihilates_of_locallyIntegrable_of_offCentralNilpotent
    (hA : Subalgebra.center F A ≠ ⊤)
    (P : SchwartzBruhat A → Prop)
    (hCut : ∀ {V : Set A} (hV : IsClopen V),
      (∀ (g : Aˣ) (x : A), conjugationHomeomorph g x ∈ V ↔ x ∈ V) →
      ∀ {f}, P f → P (Whittaker.BruhatCompatibleSupport.clopenCutoff hV f))
    (μ : Measure A) [μ.IsAddHaarMeasure] (T : Distribution A)
    (hOff : ∀ f, P f →
      (∀ z ∈ Subalgebra.center F A, ∀ x : A, IsNilpotent (x - z) → f x = 0) → T f = 0)
    (Θ : A → ℂ) (hΘ : LocallyIntegrable Θ μ)
    (hRep : ∀ f : SchwartzBruhat A, T f = ∫ x, Θ x * f x ∂μ)
    (f : SchwartzBruhat A) (hf : P f) : T f = 0 := by
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let B := projectedTracePairing (F := F) (A := A)
  let q : A → F := fun x => B x x
  have hq : Continuous q := continuous_projectedTracePairing_self
  obtain ⟨t, ht, hlt⟩ := NormedField.exists_norm_lt F (show (0 : ℝ) < 1 from zero_lt_one)
  let V (n : ℕ) : Set A := q ⁻¹' (Metric.closedBall 0 (‖t‖ ^ n))ᶜ
  have hV (n : ℕ) : IsClopen (V n) := by
    exact (IsUltrametricDist.isClopen_closedBall 0 (pow_ne_zero n ht.ne')).compl.preimage hq
  have hInv (n : ℕ) (g : Aˣ) (x : A) : conjugationHomeomorph g x ∈ V n ↔ x ∈ V n := by
    change q (conjugationHomeomorph g x) ∈ (Metric.closedBall 0 (‖t‖ ^ n))ᶜ ↔
      q x ∈ (Metric.closedBall 0 (‖t‖ ^ n))ᶜ
    rw [show q (conjugationHomeomorph g x) = q x from projectedTracePairing_self_conj g x]
  let f' (n : ℕ) := Whittaker.BruhatCompatibleSupport.clopenCutoff (hV n) f
  have hZero (n : ℕ) : T (f' n) = 0 := by
    refine hOff (f' n) (hCut (hV n) (hInv n) hf) ?_
    intro z hz x hx
    apply Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_notMem
    change ¬ q x ∈ (Metric.closedBall 0 (‖t‖ ^ n))ᶜ
    rw [show q x = 0 from projectedTracePairing_self_eq_zero hz hx]
    simp [pow_nonneg (norm_nonneg t)]
  have hIntegrable (a : SchwartzBruhat A) : Integrable (fun x => Θ x * a x) μ := by
    simpa only [smul_eq_mul, mul_comm] using
      hΘ.integrable_smul_left_of_hasCompactSupport a.continuous a.hasCompactSupport
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => Θ x * f' n x) μ := by
    exact (hIntegrable (f' n)).aestronglyMeasurable
  have hDom (n : ℕ) (x : A) : ‖Θ x * f' n x‖ ≤ ‖Θ x * f x‖ := by
    by_cases hx : x ∈ V n
    · rw [show f' n x = f x from Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_mem _ _ hx]
    · rw [show f' n x = 0 from Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_notMem _ _ hx,
        mul_zero, norm_zero]
      exact norm_nonneg _
  have hLim : ∀ᵐ x ∂μ, Tendsto (fun n => Θ x * f' n x) atTop (𝓝 (Θ x * f x)) := by
    filter_upwards [ae_projectedTracePairing_self_ne_zero hA μ] with x hx
    have hPos : 0 < ‖q x‖ := norm_pos_iff.mpr hx
    have hEventually : (fun n => Θ x * f' n x) =ᶠ[atTop] fun _ => Θ x * f x := by
      filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one ht.le hlt).eventually
        (gt_mem_nhds hPos)] with n hn
      have hMem : x ∈ V n := by simpa [V, dist_zero_right, not_le] using hn
      rw [show f' n x = f x from Whittaker.BruhatCompatibleSupport.clopenCutoff_apply_of_mem _ _ hMem]
    exact (tendsto_congr' hEventually).mpr tendsto_const_nhds
  have htend := tendsto_integral_of_dominated_convergence (fun x => ‖Θ x * f x‖)
    hMeas (hIntegrable f).norm (fun n => Eventually.of_forall (hDom n)) hLim
  have hSeq (n : ℕ) : (∫ x, Θ x * f' n x ∂μ) = 0 := (hRep _).symm.trans (hZero n)
  rw [hRep f]
  rw [show (fun n : ℕ => ∫ x, Θ x * f' n x ∂μ) = fun _ => 0 from funext hSeq] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

variable [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- In a noncommutative algebra, summable invariant distributions annihilate `D₀`
if density holds away from the central translates of the nilpotent cone. -/
theorem annihilates_regularOrbitalVanishing_of_locallyIntegrable
    (hA : Subalgebra.center F A ≠ ⊤)
    (hOff : ∀ f : SchwartzBruhat A, RegularOrbitalVanishing F A f →
      (∀ z ∈ Subalgebra.center F A, ∀ x : A, IsNilpotent (x - z) → f x = 0) →
      ∀ T : Distribution A, IsConjugationInvariant T → T f = 0)
    (μ : Measure A) [μ.IsAddHaarMeasure] (T : Distribution A) (hT : IsConjugationInvariant T)
    (Θ : A → ℂ) (hΘ : LocallyIntegrable Θ μ)
    (hRep : ∀ f : SchwartzBruhat A, T f = ∫ x, Θ x * f x ∂μ)
    (f : SchwartzBruhat A) (hVan : RegularOrbitalVanishing F A f) : T f = 0 :=
  annihilates_of_locallyIntegrable_of_offCentralNilpotent hA (RegularOrbitalVanishing F A)
    (fun hV hInv _ hg => hg.clopenCutoff hV hInv) μ T
    (fun g hg hzero => hOff g hg hzero T hT) Θ hΘ hRep f hVan

end Cutoffs

/-- Local summability gives Fourier stability in the smaller-dimension induction
for each noncommutative semisimple algebra. -/
def FourierStabilityFromOffConeStatement : Prop :=
  RegularOrbitalFourierRegularityStatement.{u, v} →
    LieAlgebraDensityOffCentralNilpotentStatement.{u, v} →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
      Subalgebra.center F A ≠ ⊤ →
      (∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSemisimpleRing B],
        finrank F B < finrank F A → RegularOrbitalDensityFor F B) →
      ∀ [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
        [MeasurableSpace Aˣ] [BorelSpace Aˣ],
        haveI := IsModuleTopology.isTopologicalRing F A
        ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
          (μ : AdditiveHaarMeasure A) (f : SchwartzBruhat A),
          RegularOrbitalVanishing F A f →
            RegularOrbitalVanishing F A (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f)

theorem fourierStabilityFromOffCone : FourierStabilityFromOffConeStatement.{u, v} := by
  intro hReg hOff F _ _ _ _ _ A _ _ _ _ hA ih _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ f hf x hx _ _ μG _ μH _ _ ν hν hconv
  obtain ⟨Θ, hΘ, hRep⟩ := hReg F A ψ B hB μ x hx μG μH ν hν hconv
  let T := distributionFourier ψ hB.isSymm hB.nondegenerate μ (orbitalDistribution x ν hconv)
  have hT : IsConjugationInvariant T := by
    rw [isConjugationInvariant_iff]
    intro g a
    change orbitalDistribution x ν hconv
      (pairingFourierSB ψ hB.isSymm hB.nondegenerate μ (pullback (conjugationHomeomorph g) a)) = _
    have hSymm : (conjugationHomeomorph g⁻¹).symm = conjugationHomeomorph g := by
      ext y
      rw [conjugationHomeomorph_symm, inv_inv]
    have hFourier := pairingFourierSB_pullback_conjugation ψ hB μ g⁻¹ a
    rw [hSymm] at hFourier
    rw [hFourier]
    exact (isConjugationInvariant_iff _).mp
      (orbitalDistribution_isConjugationInvariant x ν hν.right_invariant hconv) g _
  exact annihilates_regularOrbitalVanishing_of_locallyIntegrable hA (hOff F A ih) μ.measure T hT
    Θ hΘ hRep f hf

end Langlands.HarmonicAnalysis.UnitConjugation
