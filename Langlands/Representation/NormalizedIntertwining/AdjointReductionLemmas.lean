import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic
import Langlands.Representation.RankinSelberg.LanglandsLFactor
import Langlands.Representation.Unitary.CentralCharacterProof
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Langlands.Representation.Plancherel.LeviInvariantIwasawaExchange

/-!
# Auxiliary results for the adjoint property of normalized intertwining operators

Linear functionals that are linear on a subspace, continuity and integrability of the
`K`-pairings of induced vectors, central signs of unitarizable blocks, the identity theorem
on the convergence cones and the nonvanishing of the numerator of the normalizing factor deep
in the cone. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Polynomial

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-! ### Functionals linear on a subspace -/

/-- A function linear on a subspace `S` agrees on `S` with a linear form, so its values on
the combinations `∑ β_i v_i` lying in `S` are linear in the coefficients `β`. -/
theorem exists_coeff_of_linearOn {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (Λ : V → ℂ)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, Λ (x + y) = Λ x + Λ y)
    (hsmul : ∀ (a : ℂ), ∀ x ∈ S, Λ (a • x) = a * Λ x)
    {n : ℕ} (v : Fin n → V) :
    ∃ c : Fin n → ℂ, ∀ β : Fin n → ℂ, (∑ i, β i • v i) ∈ S →
      Λ (∑ i, β i • v i) = ∑ i, β i * c i := by
  let Λ' : S →ₗ[ℂ] ℂ :=
    { toFun := fun x => Λ x
      map_add' := fun x y => hadd x x.property y y.property
      map_smul' := fun a x => hsmul a x x.property }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend Λ'
  refine ⟨fun i => g (v i), fun β hβ => ?_⟩
  have h := congrArg (fun φ : S →ₗ[ℂ] ℂ => φ ⟨_, hβ⟩) hg
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h
  change g (∑ i, β i • v i) = Λ (∑ i, β i • v i) at h
  rw [← h, map_sum]
  simp only [map_smul, smul_eq_mul]

/-! ### Continuity of the `K`-pairings -/

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
variable {N : ℕ}

/-- The `K`-pairing integrand of two induced vectors is continuous on `K`. -/
theorem continuous_maximalCompact_pairing {B B' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {s : Fin B.length → ℂ}
    {s' : Fin B'.length → ℂ} (f : induced T B π s) (g : induced T B' π' s')
    (Φ : BlockTensor T B' π' → BlockTensor T B π → ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    Continuous (fun k : maximalCompact T N =>
      Φ (inducedEval g (k : GeneralLinear N F.Carrier))
        (inducedEval f (k : GeneralLinear N F.Carrier))) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let K' : Subgroup (maximalCompact T N) :=
    ((rightStabilizer f ⊓ rightStabilizer g : OpenSubgroup (GeneralLinear N F.Carrier)) :
      Subgroup (GeneralLinear N F.Carrier)).comap (maximalCompact T N).subtype
  have hK' : IsOpen (K' : Set (maximalCompact T N)) :=
    (rightStabilizer f ⊓ rightStabilizer g).isOpen.preimage continuous_subtype_val
  refine Langlands.Plancherel.LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant hK' _ fun k k₀ hk₀ => ?_
  change Φ (inducedEval g ((k : GeneralLinear N F.Carrier) * (k₀ : GeneralLinear N F.Carrier)))
      (inducedEval f ((k : GeneralLinear N F.Carrier) * (k₀ : GeneralLinear N F.Carrier))) = _
  have h1 : (k₀ : GeneralLinear N F.Carrier) ∈ rightStabilizer f := hk₀.1
  have h2 : (k₀ : GeneralLinear N F.Carrier) ∈ rightStabilizer g := hk₀.2
  rw [inducedEval_mul_rightStabilizer f h1, inducedEval_mul_rightStabilizer g h2]

variable (T) in
/-- `K = GL_N(O_F)` is compact. -/
theorem isCompact_maximalCompact :
    letI := T.topology
    IsCompact (maximalCompact T N : Set (GeneralLinear N F.Carrier)) := by
  let := T.topology
  let := T.fieldT2
  let := isTopologicalRing T
  exact GeneralLinearGroup.isCompact_integralSubgroup (Fin N) T.Integers T.isCompact_integers

/-- The `K`-pairing integrand of two induced vectors is integrable for every Haar measure on
`K`. -/
theorem integrable_maximalCompact_pairing {B B' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {s : Fin B.length → ℂ}
    {s' : Fin B'.length → ℂ} (f : induced T B π s) (g : induced T B' π' s')
    (Φ : BlockTensor T B' π' → BlockTensor T B π → ℂ) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    letI : MeasurableSpace (maximalCompact T N) := borel _
    ∀ (μ : Measure (maximalCompact T N)), μ.IsHaarMeasure →
      Integrable (fun k : maximalCompact T N =>
        Φ (inducedEval g (k : GeneralLinear N F.Carrier))
          (inducedEval f (k : GeneralLinear N F.Carrier))) μ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let : MeasurableSpace (maximalCompact T N) := borel _
  have : BorelSpace (maximalCompact T N) := ⟨rfl⟩
  intro μ hμ
  have : CompactSpace (maximalCompact T N) :=
    isCompact_iff_compactSpace.mp (isCompact_maximalCompact T)
  exact (continuous_maximalCompact_pairing f g Φ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ### Central signs -/

/-- An irreducible admissible unitarizable representation of `GL_n(F)` has a central sign:
`-1` acts by a real scalar. -/
theorem exists_centralSign {n : ℕ}
    (ρ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear n F.Carrier))
    (hirr : letI := T.topology; Representation.IsIrreducible ρ.representation ∧ ρ.IsAdmissible)
    (hu : letI := T.topology; IsUnitarizable ρ.representation) :
    letI := T.topology
    ∃ c : ℂ, (∀ v, ρ.representation (-1) v = c • v) ∧ starRingEnd ℂ c = c := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  obtain ⟨ω⟩ := unitarizableCentralCharacter ρ.representation hirr.2 hirr.1 hu
  have hz : (-1 : GeneralLinear n F.Carrier) ∈ Subgroup.center (GeneralLinear n F.Carrier) :=
    Subgroup.mem_center_iff.mpr fun g => by rw [neg_one_mul, mul_neg_one]
  refine ⟨(ω.character ⟨-1, hz⟩ : ℂ), fun v => ω.acts ⟨-1, hz⟩ v, ?_⟩
  have hsq : (ω.character ⟨-1, hz⟩ : ℂ) * (ω.character ⟨-1, hz⟩ : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul]
    have : (⟨-1, hz⟩ * ⟨-1, hz⟩ : Subgroup.center (GeneralLinear n F.Carrier)) = 1 :=
      Subtype.ext (by simp)
    rw [this, map_one, Units.val_one]
  rcases mul_self_eq_one_iff.mp hsq with h | h <;> rw [h] <;> simp

/-! ### The convergence cone -/

/-- An entire function of `t ∈ ℂ^m` that vanishes on a cone `Re(t_i - t_j) > C`,
`(i, j) ∈ inv(σ)`, vanishes identically. -/
theorem eq_zero_of_eq_zero_on_cone {m : ℕ} (σ : Equiv.Perm (Fin m)) (D : (Fin m → ℂ) → ℂ)
    (hD : AnalyticOnNhd ℂ D Set.univ) (C : ℝ)
    (h : ∀ t : Fin m → ℂ, (∀ ij ∈ permutationInversions m σ, C < (t ij.1 - t ij.2).re) →
      D t = 0) (t : Fin m → ℂ) : D t = 0 := by
  let U : Set (Fin m → ℂ) := {t | ∀ ij ∈ permutationInversions m σ, C < (t ij.1 - t ij.2).re}
  have hU : IsOpen U := by
    have : U = ⋂ ij ∈ permutationInversions m σ, {t : Fin m → ℂ | C < (t ij.1 - t ij.2).re} := by
      ext t
      simp [U]
    rw [this]
    exact isOpen_biInter_finset fun ij _ => isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply _).sub (continuous_apply _)))
  let t₀ : Fin m → ℂ := fun i => (((|C| + 1) * ((σ i : ℕ) : ℝ) : ℝ) : ℂ)
  have ht₀ : t₀ ∈ U := by
    intro ij hij
    simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hlt : ((σ ij.2 : ℕ) : ℝ) + 1 ≤ ((σ ij.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij.2)
    simp only [t₀, ← Complex.ofReal_sub, Complex.ofReal_re]
    have h1 : C < |C| + 1 := lt_of_le_of_lt (le_abs_self C) (lt_add_one _)
    nlinarith [abs_nonneg C]
  have hev : D =ᶠ[nhds t₀] 0 :=
    Filter.mem_of_superset (hU.mem_nhds ht₀) fun x hx => h x hx
  exact hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ t₀) hev (Set.mem_univ t)

variable (T) in
/-- If the L-polynomials do not vanish at `0`, the numerator of `r(σ, ·, t)` does not vanish
deep in the cone. -/
theorem exists_normalizingNumerator_ne_zero {m : ℕ} (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X])
    (hL : ∀ ij ∈ permutationInversions m σ, (L ij.1 ij.2).eval 0 ≠ 0) :
    ∃ C : ℝ, ∀ t : Fin m → ℂ, (∀ ij ∈ permutationInversions m σ, C < (t ij.1 - t ij.2).re) →
      normalizingNumerator T σ L t ≠ 0 := by
  have hV : ∀ᶠ x in nhds (0 : ℂ), ∀ ij ∈ permutationInversions m σ, (L ij.1 ij.2).eval x ≠ 0 :=
    (Filter.eventually_all_finset _).mpr fun ij hij =>
      (L ij.1 ij.2).continuous.continuousAt.eventually_ne (hL ij hij)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hV
  have hq : (1 : ℝ) < T.residueCardinality := by exact_mod_cast T.residueCardinality_gt_one
  have hq0 : (0 : ℝ) < T.residueCardinality := lt_trans zero_lt_one hq
  refine ⟨Real.logb T.residueCardinality (1 / δ), fun t ht => ?_⟩
  unfold normalizingNumerator
  refine Finset.prod_ne_zero_iff.mpr fun ij hij => hball ?_ ij hij
  rw [dist_zero_right, RankinSelberg.spectralPoint,
    show ((T.residueCardinality : ℕ) : ℂ) = (((T.residueCardinality : ℕ) : ℝ) : ℂ) by simp,
    Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  have hre : (-(1 + t ij.1 - t ij.2)).re = -(1 + (t ij.1 - t ij.2).re) := by
    simp [Complex.sub_re, Complex.add_re]
    ring
  rw [hre]
  calc (T.residueCardinality : ℝ) ^ (-(1 + (t ij.1 - t ij.2).re))
      < (T.residueCardinality : ℝ) ^ (-Real.logb T.residueCardinality (1 / δ)) := by
        apply Real.rpow_lt_rpow_of_exponent_lt hq
        have := ht ij hij
        linarith
    _ = δ := by
        rw [Real.rpow_neg hq0.le, Real.rpow_logb hq0 hq.ne' (by positivity)]
        simp

/-- The L-polynomials of the pair factors do not vanish at `0`. -/
theorem IsBlockPairLPolynomial.eval_zero_ne_zero {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {n t : ℕ}
    {π : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {π' : letI := F.canonicalTopologicalData.topology
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {P : ℂ[X]}
    (h : IsBlockPairLPolynomial.{uF, uV} F ψ ν π π' P) : P.eval 0 ≠ 0 := by
  cases n with
  | zero => simp [IsBlockPairLPolynomial] at h
  | succ n =>
    cases t with
    | zero => simp [IsBlockPairLPolynomial] at h
    | succ t =>
      rw [← Polynomial.coeff_zero_eq_eval_zero,
        RankinSelberg.IsLanglandsPairLPolynomial.coeff_zero h]
      exact one_ne_zero

end Langlands.NormalizedIntertwining
