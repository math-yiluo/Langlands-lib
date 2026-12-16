import Langlands.Endoscopy.Real.CompactBinaryPacketStatement
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # The actual twisted centralizer quotient of the compact binary group -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.Real

open EvenOrthogonal TraceFormula QuotientIntegration Weil.Archimedean

namespace CompactBinary

variable {d : ℝˣ} {r : ℝ} {e : Circle ≃ₜ* special 0 d}

abbrev stabilizer (t : special 0 d) := twistedCentralizer (action 0 d (-1)) t

/-- The map `1 - θ` in the real angular coordinate. -/
def angleMap (x : ℝ) := x - (-x)

theorem IsRotation.angle (he : IsRotation r e) (hr : r ^ 2 = -d.val) (x : ℝ) :
    e (Circle.exp (angleMap x)) =
      e (Circle.exp x) * (action 0 d (-1) (e (Circle.exp x)))⁻¹ := by
  rw [angleMap, Circle.exp_sub, Circle.exp_neg, div_eq_mul_inv, map_mul, map_inv,
    he.inversion hr]

theorem angle_deriv : deriv angleMap 0 = 2 := by
  have h := hasDerivAt_id' (0 : ℝ)
  exact (h.sub h.neg).deriv.trans (by norm_num)

/-- Change the orbit parameter to the left coset convention. -/
theorem IsRotation.twistedConj_eq (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (t : special 0 d) (z : Circle) :
    twistedConj (action 0 d (-1)) (e z) t = twistedOrbit e t z⁻¹ := by
  rw [twistedConj, twistedOrbit, he.inversion hr, he.inversion hr, inv_inv, map_inv]

theorem IsRotation.mem_stabilizer (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (t : special 0 d) (z : Circle) : e z ∈ stabilizer t ↔ z = 1 ∨ z = -1 := by
  obtain ⟨a, rfl⟩ := e.surjective t
  change twistedConj (action 0 d (-1)) (e z) (e a) = e a ↔ _
  rw [he.twistedConj_eq hr, he.orbit hr, e.injective.eq_iff, mul_eq_left,
    inv_pow, inv_eq_one, ← Circle.coe_eq_one, Circle.coe_pow, sq_eq_one_iff]
  exact or_congr Circle.coe_eq_one (by rw [← Circle.coe_inj, Circle.coe_neg, Circle.coe_one])

theorem IsRotation.stabilizer_eq (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (t : special 0 d) : (stabilizer t : Set (special 0 d)) = {e 1, e (-1)} := by
  ext x
  obtain ⟨z, rfl⟩ := e.surjective x
  simp only [SetLike.mem_coe, he.mem_stabilizer hr, Set.mem_insert_iff, Set.mem_singleton_iff,
    e.injective.eq_iff]

theorem IsRotation.stabilizer_finite (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (t : special 0 d) : Finite (stabilizer t) := by
  apply Set.finite_coe_iff.mpr
  rw [he.stabilizer_eq hr]
  exact (Set.finite_singleton _).insert _

theorem real_commute (e : Circle ≃ₜ* special 0 d) (x y : special 0 d) : x * y = y * x := by
  obtain ⟨z, rfl⟩ := e.surjective x
  obtain ⟨w, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, mul_comm]

section Measure

variable [MeasurableSpace (special 0 d)] [BorelSpace (special 0 d)] (t : special 0 d)
    [MeasurableSpace (stabilizer t)] [BorelSpace (stabilizer t)]
    [MeasurableSpace (LeftQuotient (stabilizer t))] [BorelSpace (LeftQuotient (stabilizer t))]
    (μ : Measure Circle) [μ.IsHaarMeasure]

omit [MeasurableSpace (special 0 d)] [BorelSpace (special 0 d)]
    [MeasurableSpace (LeftQuotient (stabilizer t))] [BorelSpace (LeftQuotient (stabilizer t))] in
/-- The synchronized centralizer gives equal mass to the two signs. -/
theorem IsRotation.half (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (η : Measure (stabilizer t)) [η.IsHaarMeasure] [IsProbabilityMeasure η]
    (x : stabilizer t) : η.real {x} = 1 / 2 := by
  have : T2Space (special 0 d) := e.toHomeomorph.t2Space
  let a : stabilizer t := ⟨e 1, (he.mem_stabilizer hr t 1).mpr (Or.inl rfl)⟩
  let b : stabilizer t := ⟨e (-1), (he.mem_stabilizer hr t (-1)).mpr (Or.inr rfl)⟩
  have hab : a ≠ b := by
    intro h
    have h' : (1 : Circle) = -1 := e.injective (congrArg Subtype.val h)
    have h'' := congrArg (fun y : Circle => (y : ℂ)) h'
    norm_num at h''
  have hu : Set.univ = ({a} : Set (stabilizer t)) ∪ {b} := by
    ext y
    have hy : y.val ∈ (stabilizer t : Set (special 0 d)) := y.property
    rw [he.stabilizer_eq hr] at hy
    exact iff_of_true (Set.mem_univ y) (hy.imp Subtype.ext Subtype.ext)
  have hsingle (y : stabilizer t) : η.real {y} = η.real {x} := by
    have h : (fun h => (x * y⁻¹) * h) ⁻¹' ({x} : Set (stabilizer t)) = {y} := by
      ext k
      simp [mul_assoc, inv_mul_eq_one, eq_comm]
    rw [measureReal_def, measureReal_def, ← h, measure_preimage_mul]
  have h : η.real Set.univ = 1 := by simp
  rw [hu, measureReal_union (Set.disjoint_singleton.mpr hab) isClosed_singleton.measurableSet,
    hsingle a, hsingle b] at h
  linarith

omit [MeasurableSpace (special 0 d)] [BorelSpace (special 0 d)]
    [MeasurableSpace (LeftQuotient (stabilizer t))] [BorelSpace (LeftQuotient (stabilizer t))] in
theorem IsRotation.mass_formula (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (η : Measure (stabilizer t)) [η.IsHaarMeasure] [IsProbabilityMeasure η]
    (x : stabilizer t) : η.real {x} * |deriv angleMap 0| = 1 := by
  rw [he.half t hr η x, angle_deriv]
  norm_num

/-- Existence of a compatible quotient measure with probability Haar measure on the stabilizer. -/
theorem IsRotation.quotient_exists (he : IsRotation r e) (hr : r ^ 2 = -d.val) :
    ∃ (η : Measure (stabilizer t)) (_ : IsHaarMeasure η) (_ : IsProbabilityMeasure η)
      (_ : IsMulRightInvariant η), CompatibleMeasureExists (stabilizer t) (μ.map e) η := by
  have : T2Space (special 0 d) := e.toHomeomorph.t2Space
  have : SecondCountableTopology (special 0 d) := e.symm.toHomeomorph.secondCountableTopology
  have : CompactSpace (special 0 d) := he.compact
  have : Finite (stabilizer t) := he.stabilizer_finite hr t
  let K : TopologicalSpace.PositiveCompacts (stabilizer t) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let η := haarMeasure K
  have : IsProbabilityMeasure η := ⟨haarMeasure_self⟩
  have : IsMulRightInvariant η := by
    apply (forall_measure_preimage_mul_right_iff η).mp
    intro x A _
    rw [show (fun y => y * x) = (fun y => x * y) from funext fun y =>
      Subtype.ext (real_commute e y.val x.val), measure_preimage_mul]
  have : IsMulRightInvariant (μ.map e) := by
    apply (forall_measure_preimage_mul_right_iff _).mp
    intro x A _
    rw [show (fun y => y * x) = (fun y => x * y) from funext fun y => real_commute e y x,
      measure_preimage_mul]
  exact ⟨η, inferInstance, inferInstance, inferInstance,
    compatibleMeasureExists (stabilizer t)
      (by rw [he.stabilizer_eq hr]; exact ((Set.finite_singleton _).insert _).isClosed) (μ.map e) η⟩

variable (η : Measure (stabilizer t)) [η.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (stabilizer t)))

omit [MeasurableSpace (special 0 d)] [BorelSpace (special 0 d)]
    [MeasurableSpace (LeftQuotient (stabilizer t))] [BorelSpace (LeftQuotient (stabilizer t))] in
theorem average_orbit (f : special 0 d → ℂ) :
    quotientAverage (stabilizer t) η (fun x => f (twistedConj (action 0 d (-1)) x t)) =
      fun q => η.real Set.univ • twistedOrbitFunction (action 0 d (-1)) t f q := by
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [quotientAverage_mk, twistedConj, twistedConj_left_mul, integral_const,
      twistedOrbitFunction_mk]

omit [BorelSpace (LeftQuotient (stabilizer t))]

/-- Keeping the centralizer volume visible distinguishes probability and counting measures. -/
theorem IsRotation.quotient_scaled (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (hν : IsCompatible (stabilizer t) (μ.map e) η ν)
    (f : special 0 d → ℂ) (hf : Continuous f) :
    Integrable (fun q => η.real Set.univ • twistedOrbitFunction (action 0 d (-1)) t f q) ν ∧
      η.real Set.univ • twistedOrbitalIntegral (action 0 d (-1)) t ν f =
        ∫ z, f (twistedOrbit e t z) ∂μ := by
  have : CompactSpace (special 0 d) := he.compact
  let F := fun x => f (twistedConj (action 0 d (-1)) x t)
  have hθ : Continuous (action 0 d (-1) : special 0 d → special 0 d) :=
    continuous_realOuterAction 0 d binarySigns (Multiplicative.ofAdd 1)
  have hF : Continuous F :=
    hf.comp ((continuous_id.inv.mul continuous_const).mul hθ)
  have hFc : HasCompactSupport F := HasCompactSupport.of_compactSpace _
  have h1 := hν.averaging_integrable F hF hFc
  have h2 := hν.integral_formula F hF hFc
  unfold F at h1 h2
  rw [average_orbit] at h1 h2
  refine ⟨h1, ?_⟩
  have hm : AEMeasurable (e : Circle → special 0 d) μ := e.continuous.measurable.aemeasurable
  rw [integral_smul] at h2
  replace h2 := h2.trans (integral_map hm hF.aestronglyMeasurable)
  simp_rw [he.twistedConj_eq hr] at h2
  exact h2.trans (integral_inv_eq_self (fun z => f (twistedOrbit e t z)) μ)

theorem IsRotation.quotient_integral (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    [IsProbabilityMeasure η] (hν : IsCompatible (stabilizer t) (μ.map e) η ν)
    (f : special 0 d → ℂ) (hf : Continuous f) :
    Integrable (twistedOrbitFunction (action 0 d (-1)) t f) ν ∧
      twistedOrbitalIntegral (action 0 d (-1)) t ν f =
        ∫ z, f (twistedOrbit e t z) ∂μ := by
  simpa using he.quotient_scaled t μ η ν hr hν f hf

/-- The scalar needed when the transfer has a single geometric summand. -/
theorem IsRotation.factor_iff (he : IsRotation r e) (hr : r ^ 2 = -d.val)
    (hν : IsCompatible (stabilizer t) (μ.map e) η ν) (c : ℂ) :
    (∀ f : special 0 d → ℂ, Continuous f →
      c * twistedOrbitalIntegral (action 0 d (-1)) t ν f =
        ∫ z, f (twistedOrbit e t z) ∂μ) ↔ c = (η.real Set.univ : ℂ) := by
  have hm (f : special 0 d → ℂ) (hf : Continuous f) :
      (η.real Set.univ : ℂ) * twistedOrbitalIntegral (action 0 d (-1)) t ν f =
        ∫ z, f (twistedOrbit e t z) ∂μ := by
    rw [← Complex.real_smul]
    exact (he.quotient_scaled t μ η ν hr hν f hf).2
  refine ⟨fun h => ?_, fun h => h.symm ▸ hm⟩
  have h1 := h (fun _ => 1) continuous_const
  have h2 := hm (fun _ => 1) continuous_const
  apply mul_right_cancel₀ _ (h1.trans h2.symm)
  intro hv
  rw [hv, mul_zero, integral_const, Complex.real_smul, mul_one] at h1
  exact measureReal_univ_ne_zero (μ := μ) (Complex.ofReal_eq_zero.mp h1.symm)

end Measure

/-- The transfer equation to a point with a specified scalar. -/
def PointTransfer (t : special 0 d) [MeasurableSpace (LeftQuotient (stabilizer t))]
    (ν : Measure (LeftQuotient (stabilizer t))) (c : ℂ)
    (f : special 0 d → ℂ) (F : Unit → ℂ) : Prop :=
  F () = c * twistedOrbitalIntegral (action 0 d (-1)) t ν f

/-- Both sums take the value of every transferred test on the point. -/
def PointIdentity {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection 0 χ)
    (s : fullParameterCentralizer φ.toFull) (e : Circle ≃ₜ* special 0 d)
    [MeasurableSpace (domain d)] [BorelSpace (domain d)] (μ : Measure Circle)
    (t : special 0 d) [MeasurableSpace (LeftQuotient (stabilizer t))]
    (ν : Measure (LeftQuotient (stabilizer t))) (c : ℂ) : Prop :=
  let p := projection φ
  ∀ (f : special 0 d → ℂ), Continuous f → ∀ F : Unit → ℂ, PointTransfer t ν c f F →
    HasRefinedCosetSum family even p correction (packet d) (fun _ => fibre d p)
      (domain d) (μ.map (liftChart e)) f s (F ()) ∧
    HasEvenExtensionSum family even p correction (packet d) (fun _ => fibre d p)
      (domain d) (μ.map (liftChart e)) f s (F ())

def HasPointComparison {χ : RealWeil →* ℤˣ} (φ : OrthogonalSection 0 χ)
    (e : Circle ≃ₜ* special 0 d) : Prop :=
  (∃ s : fullParameterCentralizer φ.toFull, parameterComponent φ.toFull s = -1) ∧
  ∀ [MeasurableSpace (special 0 d)] [BorelSpace (special 0 d)]
    [MeasurableSpace (domain d)] [BorelSpace (domain d)]
    (t : special 0 d) [MeasurableSpace (stabilizer t)] [BorelSpace (stabilizer t)]
    [MeasurableSpace (LeftQuotient (stabilizer t))] [BorelSpace (LeftQuotient (stabilizer t))]
    (μ : Measure Circle) [μ.IsHaarMeasure],
    (∃ (η : Measure (stabilizer t)) (_ : IsHaarMeasure η) (_ : IsProbabilityMeasure η)
      (_ : IsMulRightInvariant η), (∀ x, η.real {x} = 1 / 2) ∧
        CompatibleMeasureExists (stabilizer t) (μ.map e) η) ∧
    ∀ (η : Measure (stabilizer t)) [η.IsHaarMeasure] [η.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (stabilizer t))),
      IsCompatible (stabilizer t) (μ.map e) η ν →
      (∀ s : fullParameterCentralizer φ.toFull, parameterComponent φ.toFull s = -1 →
        ∀ c : ℂ, PointIdentity φ s e μ t ν c ↔ c = (η.real Set.univ : ℂ)) ∧
      (IsProbabilityMeasure η →
        ∀ f : special 0 d → ℂ, Continuous f → Integrable (twistedOrbitFunction (action 0 d (-1)) t f) ν ∧
          ∃! F, PointTransfer t ν 1 f F)

end CompactBinary

open CompactBinary

/-- For the stable compact binary parameter, the point identity forces and is forced by
the centralizer volume. Probability Haar measure makes the scalar one. -/
def CompactBinaryOrbitalStatement : Prop :=
  ∀ (d : ℝˣ), d.val < 0 → ∀ (a : ℂ) (ha : a ^ 2 = algebraMap ℝ ℂ d.val),
    ∃ e : Circle ≃ₜ* special 0 d, IsRotation (Real.sqrt (-d.val)) e ∧
      ∀ φ : OrthogonalSection 0 (realDiscriminant d a ha), φ.Stable → HasPointComparison φ e

end Langlands.Endoscopy.Real
