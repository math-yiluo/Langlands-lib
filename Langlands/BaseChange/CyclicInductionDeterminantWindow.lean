import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.DeterminantWindowOrbit

/-! # The common determinant window for cyclic automorphic induction -/

noncomputable section

namespace Langlands.BaseChange

universe u v

open MeasureTheory QuotientIntegration TraceFormula

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The two tests use exactly the same determinant window under restriction of scalars. -/
theorem determinantWindow_restrictionEmbedding [FiniteDimensional F E] (b : Module.Basis (Fin d) F E)
    (k : ℕ) (h : GeneralLinear m E) :
    determinantWindow F k (restrictionEmbedding b m h) = determinantWindow F k h := by
  rw [determinantWindow_eq_ite, determinantWindow_eq_ite, determinantNormOrder_self,
    determinant_restrictionEmbedding]
  rfl

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable [TopologicalSpace E] [IsTopologicalRing E] [Module.Finite F E]
  [IsModuleTopology F E] [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- The determinant window on conjugators converts a weighted group integral into
an orbital integral times the volume of the same window on the centralizer. -/
theorem integral_determinantWindow_weightedOrbit_eq
    (ω : GeneralLinear m E →* Circle) (hω : Continuous ω) (γ : GeneralLinear m E)
    (hωT : ∀ t ∈ glCentralizer γ, ω t = 1)
    (μT : Measure (glCentralizer γ)) [μT.IsMulLeftInvariant] [μT.IsMulRightInvariant]
    (μ : Measure (GeneralLinear m E)) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μT ν)
    (k : ℕ) (z : glCentralizer γ) (hz : determinantNormOrder F z.val = k)
    (f : GeneralLinear m E → ℂ) (hf : Continuous f)
    (hfs : HasCompactSupport (fun x => determinantWindow F k x * f (x⁻¹ * γ * x))) :
    (∫ x, determinantWindow F k x * ((ω x : ℂ) * f (x⁻¹ * γ * x)) ∂μ) =
      (∫ t : glCentralizer γ, determinantWindow F k t.val ∂μT) *
        weightedOrbitalIntegral ω γ hωT ν f := by
  let a (x : GeneralLinear m E) := determinantWindow F k x * ((ω x : ℂ) * f (x⁻¹ * γ * x))
  have ha : Continuous a :=
    (isLocallyConstant_determinantWindow k).continuous.mul
      ((continuous_subtype_val.comp hω).mul
        (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)))
  have hca : HasCompactSupport a := by
    have he : a = fun x => (ω x : ℂ) * (determinantWindow F k x * f (x⁻¹ * γ * x)) := by
      funext x
      simp only [a]
      ring
    rw [he]
    exact hfs.mul_left
  change (∫ x, a x ∂μ) = _
  rw [← hν.integral_formula a ha hca]
  have havg : quotientAverage (glCentralizer γ) μT a = fun q =>
      (∫ t : glCentralizer γ, determinantWindow F k t.val ∂μT) *
        weightedOrbitFunction ω γ hωT f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverage_mk, weightedOrbitFunction_mk]
      have hfun (t : glCentralizer γ) : a (t.val * x) =
          determinantWindow F k (t.val * x) * ((ω x : ℂ) * f (x⁻¹ * γ * x)) := by
        have ht := twistedConj_left_mul (MonoidHom.id (GeneralLinear m E)) γ t x
        simp only [MonoidHom.id_apply] at ht
        simp only [a, map_mul, hωT _ t.property, one_mul, ht]
      simp_rw [hfun]
      rw [integral_mul_const, integral_determinantWindow_mul_right _ μT k z hz x]
  rw [havg, integral_const_mul, weightedOrbitalIntegral]


/-- A finite sum of functions with compact support has compact support. -/
theorem hasCompactSupport_finset_sum {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (g : ι → X → ℂ) (hg : ∀ i ∈ s, HasCompactSupport (g i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0 : X → ℂ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- Weighted orbital integrals are additive on functions whose windowed orbits have compact
support, provided the window on the centralizer has nonzero volume: both sides are the
integrals over the group of the windowed weighted orbits, divided by that volume. -/
theorem weightedOrbitalIntegral_finset_sum_of_window
    (ω : GeneralLinear m E →* Circle) (hω : Continuous ω) (γ : GeneralLinear m E)
    (hωT : ∀ t ∈ glCentralizer γ, ω t = 1)
    (μT : Measure (glCentralizer γ)) [μT.IsMulLeftInvariant] [μT.IsMulRightInvariant]
    (μ : Measure (GeneralLinear m E)) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μT ν)
    (k : ℕ) (z : glCentralizer γ) (hz : determinantNormOrder F z.val = k)
    (hV : (∫ t : glCentralizer γ, determinantWindow F k t.val ∂μT) ≠ 0)
    {ι : Type*} (s : Finset ι) (f : ι → GeneralLinear m E → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i))
    (hfs : ∀ i ∈ s, HasCompactSupport (fun x => determinantWindow F k x * f i (x⁻¹ * γ * x))) :
    weightedOrbitalIntegral ω γ hωT ν (fun g => ∑ i ∈ s, f i g) =
      ∑ i ∈ s, weightedOrbitalIntegral ω γ hωT ν (f i) := by
  classical
  let a (i : ι) (x : GeneralLinear m E) :=
    determinantWindow F k x * ((ω x : ℂ) * f i (x⁻¹ * γ * x))
  have ha (i : ι) (hi : i ∈ s) : Integrable (a i) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (isLocallyConstant_determinantWindow k).continuous.mul
        ((continuous_subtype_val.comp hω).mul
          ((hf i hi).comp ((continuous_inv.mul continuous_const).mul continuous_id)))
    · have he : a i = fun x => (ω x : ℂ) * (determinantWindow F k x * f i (x⁻¹ * γ * x)) := by
        funext x
        simp only [a]
        ring
      rw [he]
      exact (hfs i hi).mul_left
  have hsum_cont : Continuous (fun g => ∑ i ∈ s, f i g) :=
    continuous_finsetSum s fun i hi => hf i hi
  have hsum_supp : HasCompactSupport
      (fun x => determinantWindow F k x * (∑ i ∈ s, f i (x⁻¹ * γ * x))) := by
    simp_rw [Finset.mul_sum]
    exact hasCompactSupport_finset_sum s _ hfs
  apply mul_left_cancel₀ hV
  rw [Finset.mul_sum, ← integral_determinantWindow_weightedOrbit_eq ω hω γ hωT μT μ ν hν k z hz
    _ hsum_cont hsum_supp]
  rw [Finset.sum_congr rfl fun i hi => (integral_determinantWindow_weightedOrbit_eq ω hω γ hωT
    μT μ ν hν k z hz (f i) (hf i hi) (hfs i hi)).symm]
  rw [← integral_finsetSum s ha]
  congr 1
  funext x
  simp only [a, Finset.mul_sum]

open Classical in
/-- The `κ`-orbital integral of a constant multiple. -/
theorem kappaOrbitalIntegral_const_mul {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} (κ : Kˣ →* Circle) (γ : GeneralLinear n K)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (a : ℂ) (f : GeneralLinear n K → ℂ) :
    kappaOrbitalIntegral κ γ ν (fun g => a * f g) = a * kappaOrbitalIntegral κ γ ν f := by
  unfold kappaOrbitalIntegral
  split_ifs with h
  · unfold weightedOrbitalIntegral
    rw [← integral_const_mul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk]
      ring
  · rw [mul_zero]

open Classical in
/-- If `f'` is `a` times `f` on the conjugacy class of `γ`, the `κ`-orbital integral of `f'`
at `γ` is `a` times that of `f`. -/
theorem kappaOrbitalIntegral_congr_conj_mul {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} (κ : Kˣ →* Circle) (γ : GeneralLinear n K)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (a : ℂ) (f f' : GeneralLinear n K → ℂ)
    (h : ∀ x, f' (x⁻¹ * γ * x) = a * f (x⁻¹ * γ * x)) :
    kappaOrbitalIntegral κ γ ν f' = a * kappaOrbitalIntegral κ γ ν f := by
  unfold kappaOrbitalIntegral
  split_ifs with hT
  · unfold weightedOrbitalIntegral
    rw [← integral_const_mul]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk, h]
      ring
  · rw [mul_zero]

open Classical in
/-- With the trivial character the `κ`-orbital integral is the orbital integral. -/
theorem kappaOrbitalIntegral_one {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} (γ : GeneralLinear n K)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (f : GeneralLinear n K → ℂ) :
    kappaOrbitalIntegral (1 : Kˣ →* Circle) γ ν f = orbitalIntegral γ ν f := by
  have h : ∀ c ∈ glCentralizer γ, ((1 : Kˣ →* Circle).comp GeneralLinear.determinant) c = 1 :=
    fun _ _ => rfl
  rw [kappaOrbitalIntegral, dite_eq_left_of_eq_true (eq_true h)]
  unfold weightedOrbitalIntegral orbitalIntegral twistedOrbitalIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [twistedOrbitFunction_mk, weightedOrbitFunction_mk, MonoidHom.id_apply,
      MonoidHom.comp_apply, MonoidHom.one_apply, Circle.coe_one, one_mul]

/-- If `f'` is `a` times `f` on the conjugacy class of `γ`, the orbital integral of `f'` at
`γ` is `a` times that of `f`. -/
theorem orbitalIntegral_congr_conj_mul {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] {n : ℕ} (γ : GeneralLinear n K)
    (ν : Measure (LeftQuotient (glCentralizer γ))) (a : ℂ) (f f' : GeneralLinear n K → ℂ)
    (h : ∀ x, f' (x⁻¹ * γ * x) = a * f (x⁻¹ * γ * x)) :
    orbitalIntegral γ ν f' = a * orbitalIntegral γ ν f := by
  rw [← kappaOrbitalIntegral_one, ← kappaOrbitalIntegral_one]
  exact kappaOrbitalIntegral_congr_conj_mul 1 γ ν a f f' h

open Classical in
/-- Orbital integrals are additive on functions whose windowed orbits have compact support,
provided the window on the centralizer has nonzero volume. -/
theorem orbitalIntegral_finset_sum_of_window (γ : GeneralLinear m E)
    (μT : Measure (glCentralizer γ)) [μT.IsMulLeftInvariant] [μT.IsMulRightInvariant]
    (μ : Measure (GeneralLinear m E)) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure (LeftQuotient (glCentralizer γ)))
    (hν : IsCompatible (glCentralizer γ) μ μT ν)
    (k : ℕ) (z : glCentralizer γ) (hz : determinantNormOrder F z.val = k)
    (hV : (∫ t : glCentralizer γ, determinantWindow F k t.val ∂μT) ≠ 0)
    {ι : Type*} (s : Finset ι) (f : ι → GeneralLinear m E → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i))
    (hfs : ∀ i ∈ s, HasCompactSupport (fun x => determinantWindow F k x * f i (x⁻¹ * γ * x))) :
    orbitalIntegral γ ν (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, orbitalIntegral γ ν (f i) := by
  have hT : ∀ c ∈ glCentralizer γ, ((1 : Eˣ →* Circle).comp GeneralLinear.determinant) c = 1 :=
    fun _ _ => rfl
  have hω : Continuous ((1 : Eˣ →* Circle).comp (GeneralLinear.determinant (n := m) (R := E))) := by
    rw [MonoidHom.one_comp]
    exact continuous_const
  rw [← kappaOrbitalIntegral_one, kappaOrbitalIntegral, dite_eq_left hT,
    weightedOrbitalIntegral_finset_sum_of_window _ hω γ hT μT μ ν hν k z hz hV s f hf hfs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← kappaOrbitalIntegral_one, kappaOrbitalIntegral, dite_eq_left hT]

end Langlands.BaseChange
