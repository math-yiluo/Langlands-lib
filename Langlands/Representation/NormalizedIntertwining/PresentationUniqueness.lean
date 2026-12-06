import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-!
# Uniqueness of intertwining operators from convergence and rationality

The weak integral determines the operator in its convergence chamber, and the
identity theorem determines the cleared numerators on all parameters.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}

namespace RationalFamily

variable {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

private theorem scalar_chartNumerator_analytic (P : RationalFamily π π' θ θ')
    (x : CompactChart T B π) (ℓ : CompactChart T B' π' →ₗ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun t => ℓ (P.chartNumerator (parameterPoint T t) x)) Set.univ := by
  let := T.topology
  obtain ⟨n, b, v, h⟩ := P.chartNumerator_polynomial x
  have heq (t : ι → ℂ) :
      ℓ (P.chartNumerator (parameterPoint T t) x) =
        ∑ i, regularEval T (b i) t * ℓ (v i) := by
    have ht : P.chartNumerator (parameterPoint T t) x = ∑ i, regularEval T (b i) t • v i :=
      h ⟨parameterPoint T t, Set.mem_univ _⟩
    rw [ht, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp_rw [heq]
  have ha (i : Fin n) : AnalyticOnNhd ℂ (fun t => regularEval T (b i) t * ℓ (v i))
      Set.univ := (analyticOnNhd_regularEval T (b i)).mul analyticOnNhd_const
  simpa only [Finset.sum_fn] using Finset.analyticOnNhd_sum Finset.univ (fun i _ => ha i)

set_option maxHeartbeats 1500000 in
/-- Equality of the cleared numerators on a neighborhood determines them at
every parameter. -/
theorem cross_eq_of_eventually_cross_eq (P Q : RationalFamily π π' θ θ') {t₀ : ι → ℂ}
    (h : ∀ᶠ t in 𝓝 t₀, Q.denAt t • P.num t = P.denAt t • Q.num t) :
    ∀ t, Q.denAt t • P.num t = P.denAt t • Q.num t := by
  intro t
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply compactRestriction_injective (θ' t)
  let b := Module.Free.chooseBasis ℂ (CompactChart T B' π')
  apply b.ext_elem_iff.mpr
  intro i
  let scalar (R S : RationalFamily π π' θ θ') (u : ι → ℂ) :=
    S.denAt u * b.coord i (R.chartNumerator (parameterPoint T u) (compactRestriction x))
  have han (R S : RationalFamily π π' θ θ') : AnalyticOnNhd ℂ (scalar R S) Set.univ :=
    (analyticOnNhd_regularEval T S.den).mul
      (scalar_chartNumerator_analytic R (compactRestriction x) (b.coord i))
  have hscalar : scalar P Q =ᶠ[𝓝 t₀] scalar Q P := by
    filter_upwards [h] with u hu
    let xu := extendParameter x (θ u)
    have hx := compactRestriction_extendParameter x (θ u)
    have hab : Q.denAt u • P.num u xu = P.denAt u • Q.num u xu :=
      congrArg (fun A : InducedMap T B π (θ u) π' (θ' u) => A xu) hu
    have hscaled (R S : RationalFamily π π' θ θ') :
        scalar R S u = b.coord i (compactRestriction (S.denAt u • R.num u xu)) := by
      rw [map_smul, map_smul, smul_eq_mul, R.chart, hx]
    rw [hscaled P Q, hscaled Q P, hab]
  have ht := congrFun ((han P Q).eq_of_eventuallyEq (han Q P) hscalar) t
  change b.coord i (compactRestriction (Q.denAt t • P.num t x)) =
    b.coord i (compactRestriction (P.denAt t • Q.num t x))
  simpa only [scalar, map_smul, P.chart, Q.chart, smul_eq_mul] using ht

/-- If the values agree in a neighborhood on which both denominators are
nonzero, the cleared numerators agree at every parameter. -/
theorem cross_eq_of_eventuallyEq (P Q : RationalFamily π π' θ θ') {t₀ : ι → ℂ}
    (h : ∀ᶠ t in 𝓝 t₀, P.IsRegularAt t ∧ Q.IsRegularAt t ∧ P.value t = Q.value t) :
    ∀ t, Q.denAt t • P.num t = P.denAt t • Q.num t := by
  refine P.cross_eq_of_eventually_cross_eq Q (t₀ := t₀) ?_
  filter_upwards [h] with t ⟨hp, hq, heq⟩
  have heq' := congrArg (fun A : InducedMap T B π (θ t) π' (θ' t) =>
    (P.denAt t * Q.denAt t) • A) heq
  change P.denAt t ≠ 0 at hp
  change Q.denAt t ≠ 0 at hq
  have h₁ : (P.denAt t * Q.denAt t) * (P.denAt t)⁻¹ = Q.denAt t := by
    rw [mul_right_comm, mul_inv_cancel₀ hp, one_mul]
  have h₂ : (P.denAt t * Q.denAt t) * (Q.denAt t)⁻¹ = P.denAt t := by
    rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]
  simpa only [value, smul_smul, h₁, h₂] using heq'

/-- Cross equality gives equality of the values wherever both presentations
are regular. -/
theorem value_eq_of_cross_eq (P Q : RationalFamily π π' θ θ') {t : ι → ℂ}
    (h : Q.denAt t • P.num t = P.denAt t • Q.num t)
    (hp : P.IsRegularAt t) (hq : Q.IsRegularAt t) :
    P.value t = Q.value t := by
  change P.denAt t ≠ 0 at hp
  change Q.denAt t ≠ 0 at hq
  have h' := congrArg (fun A : InducedMap T B π (θ t) π' (θ' t) =>
    ((P.denAt t)⁻¹ * (Q.denAt t)⁻¹) • A) h
  have h₁ : (P.denAt t)⁻¹ * (Q.denAt t)⁻¹ * Q.denAt t = (P.denAt t)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ hq, mul_one]
  have h₂ : (P.denAt t)⁻¹ * (Q.denAt t)⁻¹ * P.denAt t = (Q.denAt t)⁻¹ := by
    rw [mul_right_comm, inv_mul_cancel₀ hp, one_mul]
  simpa only [value, smul_smul, h₁, h₂] using h'

end RationalFamily

/-- A standard intertwining integral has at most one representing operator. -/
theorem IsIntertwiningIntegral.unique [MeasurableSpace F.Carrier] {μ : Measure F.Carrier}
    {σ : Equiv.Perm (Fin B.length)} {s : Fin B.length → ℂ}
    {A A' : InducedMap T B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (h : IsIntertwiningIntegral μ σ π s A) (h' : IsIntertwiningIntegral μ σ π s A') :
    A = A' := by
  let := T.topology
  let := isTopologicalRing T
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace N
  let := T.generalLinearNonarchimedean N
  let : MeasurableSpace (StandardIntertwining.QuotientSpace
    (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change inducedEval (A x) g = inducedEval (A' x) g
  let u := (weylRepresentative B σ : GeneralLinear N F.Carrier)⁻¹ * g
  have heq := (h x u).unique (StandardIntertwining.compactCofinal
    (B.isClosed_leviSubgroup F.Carrier)) (embeddedInducing T B π s).property (h' x u)
  have hu : weylRepresentative B σ * u = g := by simp [u]
  have heval := (PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ).symm.injective heq
  change inducedEval (A x) (weylRepresentative B σ * u) =
    inducedEval (A' x) (weylRepresentative B σ * u) at heval
  rwa [hu] at heval

/-- The strict inversion inequalities define an open chamber. -/
theorem isOpen_inversionChamber {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    IsOpen {s : Fin m → ℂ | ∀ ij ∈ permutationInversions m σ, c < (s ij.1 - s ij.2).re} := by
  have hopen := isOpen_biInter_finset (s := permutationInversions m σ)
    (f := fun ij => {s : Fin m → ℂ | c < (s ij.1 - s ij.2).re}) fun ij _ =>
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply ij.1).sub (continuous_apply ij.2)))
  simpa only [Set.ofPred_forall] using hopen

/-- The chamber is inhabited by real exponents decreasing at a sufficiently
large constant rate along the ordered blocks. -/
theorem exists_inversionChamber {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    ∃ s : Fin m → ℂ, ∀ ij ∈ permutationInversions m σ, c < (s ij.1 - s ij.2).re := by
  let d : ℝ := max c 0 + 1
  refine ⟨fun i => ((-(d * i.val) : ℝ) : ℂ), ?_⟩
  intro ij hij
  have hij' : ij.1.val + 1 ≤ ij.2.val :=
    (mem_permutationInversions_iff m σ ij).mp hij |>.1
  have hgap : (ij.1.val : ℝ) + 1 ≤ ij.2.val := by exact_mod_cast hij'
  have hd : 0 ≤ d := by dsimp [d]; linarith [le_max_right c 0]
  have hc : c < d := by dsimp [d]; linarith [le_max_left c 0]
  have hmul := mul_le_mul_of_nonneg_left hgap hd
  simp only [Complex.sub_re, Complex.ofReal_re]
  linarith

/-- The unnormalized presentations of one integral have equal cleared numerators. -/
theorem unnormalizedPresentation_cross_eq [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} {σ : Equiv.Perm (Fin B.length)}
    {P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hP : IsUnnormalizedPresentation μ σ π P) (hQ : IsUnnormalizedPresentation μ σ π Q) :
    ∀ t, Q.denAt t • P.num t = P.denAt t • Q.num t := by
  obtain ⟨c, hc⟩ := hP
  obtain ⟨d, hd⟩ := hQ
  obtain ⟨t₀, ht₀⟩ := exists_inversionChamber σ (max c d)
  refine P.cross_eq_of_eventuallyEq Q (t₀ := t₀) ?_
  filter_upwards [(isOpen_inversionChamber σ (max c d)).mem_nhds ht₀] with t ht
  obtain ⟨hp, hi⟩ := hc t fun ij hij => (le_max_left c d).trans_lt (ht ij hij)
  obtain ⟨hq, hj⟩ := hd t fun ij hij => (le_max_right c d).trans_lt (ht ij hij)
  exact ⟨hp, hq, hi.unique hj⟩

end Langlands.NormalizedIntertwining
