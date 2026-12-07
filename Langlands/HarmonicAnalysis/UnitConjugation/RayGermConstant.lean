import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentGermDilationPolynomial
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalDegreeZero
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentInvariantSpanReduction
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalConvergenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # The identity germ constant along a square dilation ray -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter MeasureTheory QuotientIntegration Set
open scoped _root_.Topology NNReal

universe u v

section Dilation

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [TopologicalSpace A]
  [IsTopologicalRing A] [ContinuousConstSMul F A]

omit [IsTopologicalRing A] in
/-- Two dilations compose to the dilation by the product. -/
theorem scalarDilation_scalarDilation (s s' : Fˣ) (f : SchwartzBruhat A) :
    scalarDilation s (scalarDilation s' f) = scalarDilation (s * s') f := by
  apply Subtype.ext
  funext X
  change (f : A → ℂ) (s'⁻¹ • s⁻¹ • X) = (f : A → ℂ) ((s * s')⁻¹ • X)
  rw [mul_inv_rev, mul_smul]

/-- Dilation commutes with conjugation by a unit. -/
theorem scalarDilation_pullback_conjugation (s : Fˣ) (u : Aˣ) (f : SchwartzBruhat A) :
    scalarDilation s (Hecke.TestFunction.pullback (conjugationHomeomorph u) f) =
      Hecke.TestFunction.pullback (conjugationHomeomorph u) (scalarDilation s f) := by
  apply Subtype.ext
  funext X
  change (f : A → ℂ) (conjugationHomeomorph u (s⁻¹ • X)) =
    (f : A → ℂ) (s⁻¹ • conjugationHomeomorph u X)
  simp only [conjugationHomeomorph_apply, Units.smul_def, mul_smul_comm, smul_mul_assoc]

/-- Composing an invariant distribution supported on the orbit closure of `X` with the
dilation by `s` gives an invariant distribution supported on the orbit closure of `s⁻¹ X`. -/
theorem comp_scalarDilation_mem_invariantSupportedIn {D : Distribution A} {X : A}
    (hD : D ∈ invariantSupportedIn ({X} : Set A)) (s : Fˣ) :
    D.comp (scalarDilation s).toLinearMap ∈
      invariantSupportedIn ({((s⁻¹ : Fˣ) : F) • X} : Set A) := by
  rw [mem_invariantSupportedIn_iff] at hD ⊢
  obtain ⟨hinv, hsupp⟩ := hD
  refine ⟨(isConjugationInvariant_iff _).2 fun u f => ?_, fun f hf => ?_⟩
  · change D (scalarDilation s (Hecke.TestFunction.pullback (conjugationHomeomorph u) f)) =
      D (scalarDilation s f)
    rw [scalarDilation_pullback_conjugation]
    exact (isConjugationInvariant_iff D).1 hinv u _
  · change D (scalarDilation s f) = 0
    apply hsupp
    intro Y hY
    rw [scalarDilation_apply]
    apply hf
    have hmap : MapsTo (fun Z : A => s⁻¹ • Z) (conjugationSaturation ({X} : Set A))
        (conjugationSaturation ({((s⁻¹ : Fˣ) : F) • X} : Set A)) := by
      intro Z hZ
      obtain ⟨u, X', hX', rfl⟩ := mem_conjugationSaturation_iff.1 hZ
      rw [mem_singleton_iff] at hX'
      subst X'
      refine mem_conjugationSaturation_iff.2 ⟨u, ((s⁻¹ : Fˣ) : F) • X, rfl, ?_⟩
      simp only [Units.smul_def, mul_smul_comm, smul_mul_assoc]
    exact map_mem_closure (continuous_const_smul _) hY hmap

end Dilation

section Modulus

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A unit of norm less than one has additive Haar modulus less than one. -/
theorem distribHaarChar_lt_one_of_norm_lt_one (t : Fˣ)
    (ht : letI := LocalGalois.localNormedField F; ‖(t : F)‖ < 1) :
    ((distribHaarChar F t : ℝ≥0) : ℝ) < 1 := by
  let := LocalGalois.localNormedField F
  rw [HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
  have hpow : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht
  by_contra h'
  have h := not_lt.mp h'
  have hlim : Tendsto (fun n : ℕ => LocalField.residueNormalizedAbsoluteValue F ((t : F) ^ n))
      atTop (𝓝 (LocalField.residueNormalizedAbsoluteValue F 0)) :=
    ((Plancherel.continuous_residueNormalizedAbsoluteValue F).tendsto 0).comp hpow
  rw [map_zero] at hlim
  have hge : ∀ n : ℕ, 1 ≤ LocalField.residueNormalizedAbsoluteValue F ((t : F) ^ n) := by
    intro n
    rw [map_pow]
    exact one_le_pow₀ h
  have := ge_of_tendsto' hlim hge
  linarith

end Modulus

section Germ

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- **The identity germ constant along a ray.** Let `X` be an element of a finite-dimensional
semisimple algebra over a nonarchimedean local field of characteristic zero, with a compatible
quotient measure on `C(X) \ Aˣ` for which its orbital integrals converge. Let `0 < |t| < 1`.
There is a scalar `b` such that for every test `f`, the orbital integrals of the dilated tests
`f(t^{2k} ·)` at `X` are eventually the values at `q^k`, `q = |t|_F⁻¹`, of a polynomial whose
constant coefficient is `b f(0)`. -/
theorem exists_rayGermConstant (X : A)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
    [BorelSpace (LeftQuotient (conjugationCentralizer X))]
    (μG : Measure Aˣ) (μH : Measure (conjugationCentralizer X)) [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer X)))
    (hν : letI := IsModuleTopology.isTopologicalRing F A
      IsCompatible (conjugationCentralizer X) μG μH ν)
    (hconv : OrbitalIntegralConverges X ν) (t : Fˣ)
    (ht : letI := LocalGalois.localNormedField F; ‖(t : F)‖ < 1) :
    letI := IsModuleTopology.isTopologicalRing F A
    letI := IsModuleTopology.toContinuousSMul F A
    ∃ b : ℂ, ∀ f : SchwartzBruhat A, ∃ P : Polynomial ℂ, P.coeff 0 = b * f 0 ∧
      ∀ᶠ k : ℕ in atTop, orbitalDistribution X ν hconv (scalarDilation (t⁻¹ ^ (2 * k)) f) =
        P.eval (((((distribHaarChar F t : ℝ≥0) : ℝ)⁻¹ : ℝ) : ℂ) ^ k) := by
  let := IsModuleTopology.isTopologicalRing F A
  let := IsModuleTopology.toContinuousSMul F A
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨hFin, hSp⟩ :=
    lieAlgebraNilpotentInvariantSpanReduction lieAlgebraNilpotentOrbitalConvergence F A
  have hG := nilpotentGermExpansion F A hFin hSp
  let O := orbitalDistribution X ν hconv
  have hO : O ∈ invariantSupportedIn ({X} : Set A) :=
    orbitalDistribution_mem_invariantSupportedIn_of_isCompatible X μG μH ν hν hconv
  let R : ℕ → Distribution A := fun k => O.comp (scalarDilation (t⁻¹ ^ (2 * k))).toLinearMap
  have hR (k : ℕ) : R k ∈ invariantSupportedIn ({((t : F) ^ 2) ^ k • X} : Set A) := by
    have h := comp_scalarDilation_mem_invariantSupportedIn hO (t⁻¹ ^ (2 * k))
    rwa [inv_pow, inv_inv, Units.val_pow_eq_pow_val, pow_mul] at h
  have hscale (k : ℕ) (f : SchwartzBruhat A) :
      R (k + 1) f = R k (scalarDilation (t⁻¹ ^ 2) f) := by
    change O (scalarDilation (t⁻¹ ^ (2 * (k + 1))) f) =
      O (scalarDilation (t⁻¹ ^ (2 * k)) (scalarDilation (t⁻¹ ^ 2) f))
    rw [scalarDilation_scalarDilation, ← pow_add, Nat.mul_succ]
  let a : ℝ := distribHaarChar F t
  have ha : 0 < a := NNReal.coe_pos.mpr distribHaarChar_pos
  have hhom : ∀ L ∈ nilpotentOrbitals A, ∃ d : ℕ,
      (∀ f, L (scalarDilation (t⁻¹ ^ 2) f) = ((a⁻¹ : ℝ) : ℂ) ^ d * L f) ∧
      (d = 0 → ∃ b : ℂ, ∀ f, L f = b * f 0) := by
    intro L hL
    obtain ⟨d, hd, hd0⟩ := exists_nilpotentOrbitalDegree F A L hL
    refine ⟨d, fun f => ?_, hd0⟩
    have h := hd t⁻¹ f
    simpa only [a, map_inv, NNReal.coe_inv] using h
  exact exists_nilpotentGermDilationPolynomial hG t ht X R hR hscale ha hhom

/-- If the values of a germ polynomial along the ray are eventually a constant `c`, then its
constant coefficient is `c`. -/
theorem coeff_zero_eq_of_eventually_eval_eq_const {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    {P : Polynomial ℂ} {c : ℂ}
    (h : ∀ᶠ k : ℕ in atTop, P.eval (((a⁻¹ : ℝ) : ℂ) ^ k) = c) :
    P.coeff 0 = c := by
  have hPQ : P = Polynomial.C c :=
    germDilationPolynomial_eq_of_eventually_eval_eq ha ha1
      (h.mono fun k hk => by rw [hk, Polynomial.eval_C])
  rw [hPQ, Polynomial.coeff_C_zero]

end Germ

end Langlands.HarmonicAnalysis.UnitConjugation
