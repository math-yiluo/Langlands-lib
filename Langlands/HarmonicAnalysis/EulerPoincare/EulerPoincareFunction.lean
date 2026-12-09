import Langlands.HarmonicAnalysis.EulerPoincare.ParahoricVolume
import Langlands.Algebra.DivisionParahoricCounting
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing
import Langlands.HarmonicAnalysis.Bicharacter.Fourier

/-! # The Euler–Poincaré function on `M_m(D)` and its elliptic orbital integrals

Let `B ≅ M_m(D)` (via `e`) with `D` a central division algebra over a nonarchimedean local field
`K` and `n = m d` the reduced degree of `B`. For a left Haar measure `μ` on `Bˣ` this module
defines

  `f = ∑_T (-1)^{|T|-1} / (n μ(P_T)) · 1_{e⁻¹ 𝔄_T}`,

the sum over the nonempty `T ⊆ {0, …, m-1}`, where `𝔄_T` is the parahoric order and `P_T` the
parahoric subgroup of type `T`. It computes `f(0)`. For `m > 0` and a Haar measure `μ`, it shows
that for every `Y ∈ B` whose orbit map `C g ↦ g⁻¹ Y g` is a closed embedding, whose centralizer
`C` has degrees `h ℤ` with `h > 0` and compact degree-zero part `C₀`, and for which `e(s Y)`
stabilizes a lattice, `(μ_C.real C₀ : ℂ) · ∫_{C \ Bˣ} f(s g⁻¹ Y g) dν = h / n`. Here `μ_C` is a
left- and right-invariant measure on `C`, `ν` a compatible quotient measure, the integral is the
total Bochner integral, and `μ_C.real C₀` is the real-valued measure of `C₀`, the usual volume
when `μ_C C₀` is finite.
-/

noncomputable section

open Matrix MeasureTheory Set Langlands.CentralDivision Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis.UnitConjugation ValuativeRel

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

variable {K D : Type u} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
  {B : Type u} [Ring B] [Algebra K B]

section Units

variable (K D) in
/-- The isomorphism `Bˣ ≃ GL_m(D)` of unit groups induced by `e`. -/
def algUnitsEquiv (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    Bˣ ≃* (Matrix (Fin m) (Fin m) D)ˣ :=
  Units.mapEquiv e.toRingEquiv.toMulEquiv

theorem algUnitsEquiv_apply (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (g : Bˣ) :
    (algUnitsEquiv K D e g : Matrix (Fin m) (Fin m) D) = e g := rfl

/-- Transport of a scaled conjugate along `e`. -/
theorem algEquiv_smul_conj (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (s : Kˣ) (Y : B) (g : Bˣ) :
    e (s • (((g⁻¹ : Bˣ) : B) * Y * (g : B))) =
      (((algUnitsEquiv K D e g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) *
        e (s • Y) * (algUnitsEquiv K D e g : Matrix (Fin m) (Fin m) D) := by
  rw [← smul_mul_assoc, ← mul_smul_comm, map_mul, map_mul, ← map_inv]
  rfl

variable [TopologicalSpace K] [TopologicalSpace D] [IsModuleTopology K D] [TopologicalSpace B]
  [IsModuleTopology K B]

theorem continuous_algUnitsEquiv (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    Continuous (algUnitsEquiv K D e) :=
  Continuous.units_map e.toRingEquiv.toMulEquiv.toMonoidHom (algEquivHomeomorph K D e).continuous

theorem continuous_algUnitsEquiv_symm (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    Continuous (algUnitsEquiv K D e).symm :=
  Continuous.units_map e.toRingEquiv.toMulEquiv.symm.toMonoidHom
    (algEquivHomeomorph K D e).symm.continuous

end Units

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K D] [Algebra.IsCentral K D] [TopologicalSpace D] [IsModuleTopology K D]
  [TopologicalSpace B] [IsModuleTopology K B]

section Function

variable (K D) in
/-- The preimage `e⁻¹ 𝔄_T` in `B` of the parahoric order of type `T`. -/
def algParahoricOrder (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (T : Finset ℤ) : AddSubgroup B :=
  (parahoricOrder K D m T).toAddSubgroup.comap (e : B →+ Matrix (Fin m) (Fin m) D)

omit [TopologicalSpace D] [IsModuleTopology K D] [TopologicalSpace B] [IsModuleTopology K B] in
theorem mem_algParahoricOrder {e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D} {T : Finset ℤ} {X : B} :
    X ∈ algParahoricOrder K D e T ↔ e X ∈ parahoricOrder K D m T := Iff.rfl

theorem isOpen_algParahoricOrder (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (T : Finset ℤ) :
    IsOpen (algParahoricOrder K D e T : Set B) :=
  (isOpen_parahoricOrder T).preimage (algEquivHomeomorph K D e).continuous

theorem isCompact_algParahoricOrder (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) {T : Finset ℤ}
    (hT : T.Nonempty) : IsCompact (algParahoricOrder K D e T : Set B) :=
  (algEquivHomeomorph K D e).isCompact_preimage.mpr (isCompact_parahoricOrder hT)

theorem nonempty_of_mem_cyclicTypes {T : Finset ℤ} (hT : T ∈ cyclicTypes m) : T.Nonempty :=
  (Finset.mem_filter.mp hT).2

theorem subset_of_mem_cyclicTypes {T : Finset ℤ} (hT : T ∈ cyclicTypes m) :
    T ⊆ Finset.Ico 0 (m : ℤ) :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1

variable [MeasurableSpace Bˣ]

variable (K D) in
/-- The coefficient `(-1)^{|T|-1} / (n μ(P_T))` of `1_{e⁻¹ 𝔄_T}` in the Euler–Poincaré function,
where `n = m d` and `P_T` is the parahoric subgroup of type `T`. -/
def eulerPoincareCoeff (μ : Measure Bˣ) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (T : Finset ℤ) : ℂ :=
  (-1) ^ (T.card - 1) / (((m * CentralSimple.reducedDegree K D : ℕ) : ℂ) *
    (μ.real (algUnitsEquiv K D e ⁻¹' (parahoricUnits K D m T : Set _)) : ℂ))

variable [IsTopologicalAddGroup B]

theorem eulerPoincareFunction_mem (μ : Measure Bˣ) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    (∑ T ∈ cyclicTypes m, eulerPoincareCoeff K D μ e T •
      (algParahoricOrder K D e T : Set B).indicator fun _ => (1 : ℂ)) ∈
        schwartzBruhatSubmodule B :=
  Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _
    (indicator_one_mem_schwartzBruhatSubmodule _
      (isCompact_algParahoricOrder e (nonempty_of_mem_cyclicTypes hT))
      (isOpen_algParahoricOrder e T))

variable (K D) in
/-- **The Euler–Poincaré function** `∑_T (-1)^{|T|-1} / (n μ(P_T)) · 1_{e⁻¹ 𝔄_T}` on `B`, the
sum running over the nonempty subsets `T ⊆ [0, m)` (`cyclicTypes m`), with `n = m d`. -/
def eulerPoincareFunction (μ : Measure Bˣ) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    SchwartzBruhat B :=
  ⟨_, eulerPoincareFunction_mem μ e⟩

theorem eulerPoincareFunction_apply (μ : Measure Bˣ) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (X : B) :
    eulerPoincareFunction K D μ e X = ∑ T ∈ cyclicTypes m,
      (algParahoricOrder K D e T : Set B).indicator (fun _ => eulerPoincareCoeff K D μ e T) X := by
  classical
  change (∑ T ∈ cyclicTypes m, eulerPoincareCoeff K D μ e T •
    (algParahoricOrder K D e T : Set B).indicator fun _ => (1 : ℂ)) X = _
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

theorem eulerPoincareFunction_zero (μ : Measure Bˣ) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    eulerPoincareFunction K D μ e 0 = ∑ T ∈ cyclicTypes m, eulerPoincareCoeff K D μ e T := by
  rw [eulerPoincareFunction_apply]
  exact Finset.sum_congr rfl fun T _ =>
    Set.indicator_of_mem (algParahoricOrder K D e T).zero_mem _

end Function

section Value

variable [Algebra.IsCentral K B] [FiniteDimensional K B] [IsSimpleRing B] [IsTopologicalRing B]
  [LocallyCompactSpace B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- **The value at zero.** For `m > 0` and the Haar measure `μ_ψ` on `Bˣ` attached to the
reduced-trace self-dual measure of `ψ`, `f(0) = (-1)^{m-1} q^{n(n+1)/2} √(q^{-c n²}) / (n (q^n - 1))`,
where `n = m d`, `q` is the order of the residue field of `K` and `c` the conductor exponent
of `ψ`. -/
theorem eulerPoincareFunction_zero_eq (ψ : UnitaryAdditiveCharacter K)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (hm : 0 < m) :
    eulerPoincareFunction K D (reducedTraceUnitHaar K B ψ) e 0 =
      (-1 : ℂ) ^ (m - 1) * (eulerPoincareConstant (Nat.card 𝓀[K]) (additiveConductorExp ψ)
        (m * CentralSimple.reducedDegree K D) : ℂ) := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_cyclicTypes_div_measureReal_div ψ e
    (algUnitsEquiv K D e) (continuous_algUnitsEquiv e) (fun _ => rfl) hm)
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast] at h
  rw [eulerPoincareFunction_zero, ← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [eulerPoincareCoeff, div_div, mul_comm]

end Value

section Orbital

variable [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  [LocallyCompactSpace Bˣ] {Y : B}

omit [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
/-- Let `m > 0`, let the orbit map of `Y` be a closed embedding, and let the degree
`deg = matDeg ∘ e` on the centralizer `C` of `Y` have image `h ℤ` with `h > 0` (every element of
`C` has degree divisible by `h`, and some element of `C` has degree `h`), with compact degree-zero
part. Then for a nonempty type `T`, a scalar `s ∈ Kˣ` and integers `a`, `b`, the conjugators `g`
with `g⁻¹ e(s Y) g ∈ 𝔄_T` and degree in `[a, b]` form a compact set. -/
theorem isCompact_setOf_conj_mem_parahoricOrder (hm : 0 < m)
    (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D) (hemb : Topology.IsClosedEmbedding (orbitalPoint Y))
    {h : ℤ} (hh : 0 < h)
    (hdvd : ∀ c ∈ conjugationCentralizer Y, h ∣ matDeg K D m (algUnitsEquiv K D e c))
    {c₁ : Bˣ} (hc₁ : c₁ ∈ conjugationCentralizer Y)
    (hdeg₁ : matDeg K D m (algUnitsEquiv K D e c₁) = h)
    (hC₀ : IsCompact {c : Bˣ | c ∈ conjugationCentralizer Y ∧
      matDeg K D m (algUnitsEquiv K D e c) = 0}) (s : Kˣ) {T : Finset ℤ} (hT : T.Nonempty)
    (a b : ℤ) :
    IsCompact {g : Bˣ | (((algUnitsEquiv K D e g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) :
      Matrix (Fin m) (Fin m) D) * e (s • Y) * (algUnitsEquiv K D e g : Matrix (Fin m) (Fin m) D) ∈
        parahoricOrder K D m T ∧ matDeg K D m (algUnitsEquiv K D e g) ∈ Icc a b} := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  set φ := algUnitsEquiv K D e
  have hφ : Continuous φ := continuous_algUnitsEquiv e
  set deg : Bˣ → ℤ := fun g => matDeg K D m (φ g) with hdegdef
  have hdeg : Continuous deg := (isLocallyConstant_matDeg_comp K D hm φ hφ).continuous
  have hmul : ∀ a b, deg (a * b) = deg a + deg b := fun a b => by
    simp only [hdegdef, map_mul, matDeg_mul hm]
  have hQ : IsCompact (orbitalPoint Y ⁻¹'
      ((fun X : B => s • X) ⁻¹' (algParahoricOrder K D e T : Set B))) :=
    hemb.isCompact_preimage
      ((Homeomorph.smul s).isCompact_preimage.mpr (isCompact_algParahoricOrder e hT))
  obtain ⟨Ω, hΩ, hsub⟩ := exists_isCompact_window deg hdeg hmul (conjugationCentralizer Y) hh
    hdvd hc₁ hdeg₁ hC₀ hQ a b
  have hconj : Continuous fun g : Bˣ => (((φ g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) :
      Matrix (Fin m) (Fin m) D) * e (s • Y) * (φ g : Matrix (Fin m) (Fin m) D) :=
    ((Units.continuous_coe_inv.comp hφ).mul continuous_const).mul (Units.continuous_val.comp hφ)
  refine hΩ.of_isClosed_subset (((isClosed_parahoricOrder T).preimage hconj).inter
    ((isClosed_discrete (Icc a b)).preimage hdeg)) fun g hg => hsub ⟨?_, hg.2⟩
  change e (s • orbitalPoint Y (leftQuotientMap _ g)) ∈ parahoricOrder K D m T
  rw [orbitalPoint_mk, algEquiv_smul_conj]
  exact hg.1

variable [MeasurableSpace (conjugationCentralizer Y)] [BorelSpace (conjugationCentralizer Y)]
  [MeasurableMul (conjugationCentralizer Y)]
  [MeasurableSpace (LeftQuotient (conjugationCentralizer Y))]

/-- **The orbital integrals of the Euler–Poincaré function.** Let `m > 0`, let `μG` be a Haar
measure on `Bˣ`, and let `Y ∈ B` have orbit map a closed embedding. Let the degree
`deg = matDeg ∘ e` on the centralizer `C` of `Y` have image `h ℤ` with `h > 0` (every element of
`C` has degree divisible by `h`, and some element of `C` has degree `h`), with compact degree-zero
part `C₀`, and let `e(s Y)` stabilize a lattice of `D^m` for a scalar `s ∈ Kˣ`. Then for a left-
and right-invariant measure `μ_C` on `C` and a quotient measure `ν` compatible with `μG` and
`μ_C`, `(μ_C.real C₀ : ℂ) · ∫_{C \ Bˣ} f(s g⁻¹ Y g) dν = h / n`, where `f` is the Euler–Poincaré
function of `μG`, `n = m d`, the integral is the total Bochner integral, and `μ_C.real C₀` is the
real-valued measure of `C₀` (the usual volume when `μ_C C₀` is finite, as for a Haar measure on
`C`, and `0` when `μ_C C₀ = ∞`). -/
theorem measureReal_mul_integral_orbitalIntegrand_eulerPoincareFunction
    (μG : Measure Bˣ) [μG.IsHaarMeasure] (hm : 0 < m) (e : B ≃ₐ[K] Matrix (Fin m) (Fin m) D)
    (μC : Measure (conjugationCentralizer Y)) [μC.IsMulLeftInvariant] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer Y)))
    (hν : IsCompatible (conjugationCentralizer Y) μG μC ν)
    (hemb : Topology.IsClosedEmbedding (orbitalPoint Y)) {h : ℤ} (hh : 0 < h)
    (hdvd : ∀ c ∈ conjugationCentralizer Y, h ∣ matDeg K D m (algUnitsEquiv K D e c))
    {c₁ : Bˣ} (hc₁ : c₁ ∈ conjugationCentralizer Y)
    (hdeg₁ : matDeg K D m (algUnitsEquiv K D e c₁) = h)
    (hC₀ : IsCompact {c : Bˣ | c ∈ conjugationCentralizer Y ∧
      matDeg K D m (algUnitsEquiv K D e c) = 0}) (s : Kˣ)
    (hne : ∃ L, IsLattice K D m L ∧ latMap m (e (s • Y)) L ≤ L) :
    (μC.real {x : conjugationCentralizer Y | matDeg K D m (algUnitsEquiv K D e x) = 0} : ℂ) *
        ∫ q, orbitalIntegrand Y (scalarDilation s⁻¹ (eulerPoincareFunction K D μG e)) q ∂ν =
      h / ((m * CentralSimple.reducedDegree K D : ℕ) : ℂ) := by
  classical
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  set φ := algUnitsEquiv K D e
  have hφ : Continuous φ := continuous_algUnitsEquiv e
  set deg : Bˣ → ℤ := fun g => matDeg K D m (φ g) with hdegdef
  have hdeg : Continuous deg := (isLocallyConstant_matDeg_comp K D hm φ hφ).continuous
  have hmul : ∀ a b, deg (a * b) = deg a + deg b := fun a b => by
    simp only [hdegdef, map_mul, matDeg_mul hm]
  set f := eulerPoincareFunction K D μG e
  set Y' := e (s • Y)
  set n := m * CentralSimple.reducedDegree K D
  set c := eulerPoincareCoeff K D μG e
  set conj : Bˣ → Matrix (Fin m) (Fin m) D := fun g =>
    (((φ g)⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * Y' *
      (φ g : Matrix (Fin m) (Fin m) D) with hconjdef
  have hconj : Continuous conj :=
    ((Units.continuous_coe_inv.comp hφ).mul continuous_const).mul (Units.continuous_val.comp hφ)
  -- the sets of conjugators of type `T` and degree `j`
  set X : Finset ℤ → ℤ → Set Bˣ := fun T j =>
    {g | conj g ∈ parahoricOrder K D m T ∧ deg g = j} with hXdef
  have hXc : ∀ T ∈ cyclicTypes m, ∀ j, IsCompact (X T j) := fun T hT j => by
    convert isCompact_setOf_conj_mem_parahoricOrder hm e hemb hh hdvd hc₁ hdeg₁ hC₀ s
      (nonempty_of_mem_cyclicTypes hT) j j using 1
    ext g
    simp only [hXdef, mem_ofPred_eq, Icc_self, mem_singleton_iff]
    rfl
  have hXo : ∀ T j, IsOpen (X T j) := fun T j =>
    ((isOpen_parahoricOrder T).preimage hconj).inter ((isOpen_discrete {j}).preimage hdeg)
  have hfinT : ∀ T ∈ cyclicTypes m, ∀ j, (stableChains K D m Y' j T).Finite := fun T hT j =>
    finite_stableChains hm (nonempty_of_mem_cyclicTypes hT) φ hφ (hXc T hT j)
  have hμX : ∀ T ∈ cyclicTypes m, ∀ j, μG.real (X T j) =
      (stableChains K D m Y' j T).ncard * μG.real (φ ⁻¹' (parahoricUnits K D m T : Set _)) :=
    fun T hT j => by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal (measure_setOf_conj_mem_parahoricOrder μG hm
        (subset_of_mem_cyclicTypes hT) (nonempty_of_mem_cyclicTypes hT) φ hφ (hfinT T hT j))
  have hPpos : ∀ T ∈ cyclicTypes m,
      μG.real (φ ⁻¹' (parahoricUnits K D m T : Set _)) ≠ 0 := fun T hT => by
    have ho : IsOpen (φ ⁻¹' (parahoricUnits K D m T : Set _)) :=
      (isOpen_parahoricUnits T).preimage hφ
    have hc : IsCompact (φ ⁻¹' (parahoricUnits K D m T : Set _)) := by
      have hpre : φ ⁻¹' (parahoricUnits K D m T : Set _) =
          φ.symm '' (parahoricUnits K D m T : Set _) := by
        ext g
        refine ⟨fun hg => ⟨φ g, hg, φ.symm_apply_apply g⟩, ?_⟩
        rintro ⟨x, hx, rfl⟩
        simpa using hx
      rw [hpre]
      exact (isCompact_parahoricUnits (nonempty_of_mem_cyclicTypes hT)).image
        (continuous_algUnitsEquiv_symm e)
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (ho.measure_pos μG ⟨1, by simp [(parahoricUnits K D m T).one_mem]⟩).ne'
      hc.measure_lt_top.ne).ne'
  -- the alternating count of stable chains in each degree
  have hcount : ∀ j : ℤ, ∑ T ∈ cyclicTypes m,
      (-1 : ℂ) ^ (T.card - 1) * ((stableChains K D m Y' j T).ncard : ℂ) = 1 := fun j => by
    have hfin : {L | IsLattice K D m L ∧ latMap m Y' L ≤ L ∧ j ≤ latIdx K D m L ∧
        latIdx K D m L < j + m}.Finite := by
      refine (finite_setOf_stableLattice (a := j) (b := j + m - 1) hm φ hφ ?_).subset
        fun L ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by omega⟩
      exact isCompact_setOf_conj_mem_parahoricOrder hm e hemb hh hdvd hc₁ hdeg₁ hC₀ s
        (Finset.singleton_nonempty 0) _ _
    have := congrArg (Int.cast : ℤ → ℂ) (sum_ncard_stableChains hm hne j hfin)
    push_cast at this
    exact this
  -- the integrand as a finite sum of indicators
  have hpt : ∀ g : Bˣ, (deg ⁻¹' Ico 0 h).indicator
      (fun g : Bˣ => (scalarDilation s⁻¹ f : B → ℂ) (((g⁻¹ : Bˣ) : B) * Y * (g : B))) g =
      ∑ j ∈ Finset.Ico 0 h, ∑ T ∈ cyclicTypes m, (X T j).indicator (fun _ => c T) g := by
    intro g
    have hterm : ∀ j, ∀ T, (X T j).indicator (fun _ => c T) g = if deg g = j then
        (algParahoricOrder K D e T : Set B).indicator (fun _ => c T)
          (s • (((g⁻¹ : Bˣ) : B) * Y * (g : B))) else 0 := fun j T => by
      have hmem : s • (((g⁻¹ : Bˣ) : B) * Y * (g : B)) ∈ (algParahoricOrder K D e T : Set B) ↔
          conj g ∈ parahoricOrder K D m T := by
        rw [SetLike.mem_coe, mem_algParahoricOrder, algEquiv_smul_conj]
      by_cases hj : deg g = j
      · simp only [hj, ↓reduceIte, Set.indicator_apply, hXdef, mem_ofPred_eq, and_true, hmem]
      · simp only [hj, ↓reduceIte]
        exact Set.indicator_of_notMem (fun hg => hj hg.2) _
    simp_rw [hterm]
    rw [Finset.sum_congr rfl fun j _ => (Finset.sum_ite_irrel _ _ _ _ : _)]
    simp only [Finset.sum_const_zero]
    rw [Finset.sum_ite_eq, Set.indicator_apply, scalarDilation_apply, inv_inv,
      eulerPoincareFunction_apply]
    simp only [mem_preimage, Set.mem_Ico, Finset.mem_Ico]
    rfl
  rw [measureReal_mul_integral_orbitalIntegrand μG μC ν hν hemb deg hdeg hmul hh hdvd hc₁ hdeg₁
    hC₀ _ (SchwartzBruhat.continuous _) (SchwartzBruhat.hasCompactSupport _)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  have hint : ∀ T ∈ cyclicTypes m, ∀ j, Integrable ((X T j).indicator fun _ => c T) μG :=
    fun T hT j => (integrable_indicator_iff (hXo T j).measurableSet).mpr
      (integrableOn_const (hXc T hT j).measure_lt_top.ne)
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun T hT => hint T hT j]
  rw [Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun T hT => hint T hT j]
  have hj : ∀ j : ℤ, ∑ T ∈ cyclicTypes m, ∫ g, (X T j).indicator (fun _ => c T) g ∂μG =
      1 / (n : ℂ) := fun j => by
    rw [← hcount j, Finset.sum_div]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [integral_indicator_const _ (hXo T j).measurableSet, hμX T hT j, Complex.real_smul]
    have hP : (μG.real (φ ⁻¹' (parahoricUnits K D m T : Set _)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hPpos T hT)
    change ((_ : ℝ) : ℂ) * ((-1) ^ (T.card - 1) /
      ((n : ℂ) * (μG.real (φ ⁻¹' (parahoricUnits K D m T : Set _)) : ℂ))) = _
    push_cast
    rcases eq_or_ne (n : ℂ) 0 with hn | hn
    · simp [hn]
    · field_simp
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Int.card_Ico, sub_zero,
    nsmul_eq_mul]
  rw [show ((h.toNat : ℕ) : ℂ) = (h : ℂ) by exact_mod_cast Int.toNat_of_nonneg hh.le]
  ring

end Orbital

end Langlands.HarmonicAnalysis.EulerPoincare
