import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.Analysis.Local.CentralQuotientOrbitalMeasure
import Langlands.Representation.Character.Basic
import Langlands.Representation.Unitary.SquareIntegrableProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Traces of window cut-offs of matrix coefficients

Let `G` be a locally profinite group with centre `Z`, `π` a smooth representation of `G` with
formal degree `d` on `G ⧸ Z`, and `f = 1_U · (g ↦ ℓ(π(g⁻¹) v))` the inverse matrix coefficient of
`(v, ℓ)` cut off to a measurable set `U`. If every coset `Z g` meets `U` in a set of the same
measure `κ`, then the Weil integral formula along `Z` and the Schur orthogonality relations give

`π(f) u = κ d⁻¹ ℓ(u) v`   and   `tr π(f) = κ d⁻¹ ℓ(v)`

(`integratedAction_window_coefficient`, `distribution_window_coefficient`). For an order map
`o : H → ℤ` and `m > 0`, the sets `{a | m o(a) + j ∈ [0, m)}` are translates of the kernel of `o`,
which computes `κ` for the order windows of `GL_n(F)` and of the units of a division algebra
(`measure_setOf_window_eq`).
-/

noncomputable section

namespace Langlands.Representation

open MeasureTheory HarmonicAnalysis Langlands.BaseChange Langlands.QuotientIntegration
  Langlands.Induction

universe uG uV uH

section Separation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Smooth linear forms separate the vectors of a smooth representation of a locally profinite
group. -/
theorem eq_of_forall_smoothDual_apply_eq (π : _root_.Representation ℂ G V) (hπ : IsSmooth π)
    {x y : V} (h : ∀ L : SmoothDual π, L.val x = L.val y) : x = y := by
  by_contra hne
  have hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K := by
    intro K
    obtain ⟨H, hHc, hHK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 (K : Set G)
      (K.isOpen.mem_nhds K.one_mem)
    exact ⟨H, hHc, fun x hx => hHK hx⟩
  obtain ⟨L, hL⟩ := Langlands.exists_smoothDual_apply_ne_zero_of_compact_cofinal hcof π hπ
    (sub_ne_zero.mpr hne)
  exact hL (by rw [map_sub, h, sub_self])

end Separation

section WindowCoefficient

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
  [MeasurableMul (Subgroup.center G)]
  [MeasurableSpace (QuotientIntegration.LeftQuotient (Subgroup.center G))]
  [BorelSpace (QuotientIntegration.LeftQuotient (Subgroup.center G))]
  [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- **The integrated action of a window cut-off coefficient.** Let `σ` be a quotient measure on
`Z \ G` compatible with Haar measures `μ` on `G` and `η` on the centre `Z`, such that its image
`σ'` on `G ⧸ Z` under inversion is inversion invariant, and let `d` be the formal degree of `π`
for `σ'`. If `f = 1_U · (g ↦ ℓ(π(g⁻¹) v))` and every coset `Z g` meets `U` in a set of
`η`-measure `κ`, then `π(f) u = κ d⁻¹ ℓ(u) v`. -/
theorem integratedAction_window_coefficient (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (η : Measure (Subgroup.center G)) [η.IsMulRightInvariant]
    {σ : Measure (QuotientIntegration.LeftQuotient (Subgroup.center G))}
    (hσ : IsCompatible (Subgroup.center G) μ η σ)
    [(Measure.map (quotientInversion (Subgroup.center G)) σ).IsInvInvariant]
    (π : _root_.Representation ℂ G V) (hπ : IsSmooth π) {d : ℝ}
    (hd : IsCentralFormalDegree (Measure.map (quotientInversion (Subgroup.center G)) σ) π d)
    {U : Set G} (hU : MeasurableSet U) {κ : ℝ}
    (hκ : ∀ g : G, η.real {z | z.val * g ∈ U} = κ) (v : V) (ℓ : SmoothDual π)
    (f : SchwartzBruhat G) (hf : ∀ g, f g = U.indicator (fun x => ℓ.val (π x⁻¹ v)) g)
    (u : V) :
    Hecke.integratedAction μ π hπ f u = ((κ : ℂ) * (d : ℂ)⁻¹ * ℓ.val u) • v := by
  classical
  let Z := Subgroup.center G
  refine eq_of_forall_smoothDual_apply_eq π hπ (fun L => ?_)
  rw [Hecke.integratedAction_dual, map_smul, smul_eq_mul]
  obtain ⟨s, hs, -, hsInt⟩ := hd.2 u v L ℓ
  -- the integrand of the Schur orthogonality relation, invariant under the centre
  let Φ : G → ℂ := fun g => L.val (π g u) * ℓ.val (π g⁻¹ v)
  have hΦ : ∀ z : Z, ∀ g, Φ (z.val * g) = Φ g := by
    intro z g
    have hmk : (QuotientGroup.mk (z.val * g) : G ⧸ Z) = QuotientGroup.mk g := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z.val).mpr z.2, one_mul]
    calc Φ (z.val * g) = s (QuotientGroup.mk (z.val * g)) := (hs _).symm
      _ = s (QuotientGroup.mk g) := by rw [hmk]
      _ = Φ g := hs g
  -- the integrand of `L(π(f) u)`
  let F' : G → ℂ := fun g => f g * L.val (π g u)
  have hcont : Continuous F' :=
    f.continuous.mul ((Hecke.orbitMap_locallyConstant π (hπ u)).comp L.val).continuous
  have hsupp : HasCompactSupport F' := f.hasCompactSupport.mul_right
  -- its average over the centre
  have havg : quotientAverage Z η F' = fun q => (κ : ℂ) * descend Z Φ hΦ q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk, descend_mk]
      have hS : MeasurableSet {z : Z | z.val * g ∈ U} :=
        (continuous_subtype_val.mul continuous_const).measurable hU
      have hpt : (fun z : Z => F' (z.val * g)) =
          {z : Z | z.val * g ∈ U}.indicator (fun _ => Φ g) := by
        funext z
        change f (z.val * g) * L.val (π (z.val * g) u) = _
        rw [hf, Set.indicator_apply, Set.indicator_apply]
        by_cases hz : z.val * g ∈ U
        · rw [ite_eq_left hz, ite_eq_left (show z ∈ {z : Z | z.val * g ∈ U} from hz), ← hΦ z g]
          exact mul_comm _ _
        · rw [ite_eq_right hz, ite_eq_right (show z ∉ {z : Z | z.val * g ∈ U} from hz), zero_mul]
      rw [hpt, integral_indicator_const _ hS, hκ, Complex.real_smul]
  have hW := hσ.integral_formula F' hcont hsupp
  rw [havg, integral_const_mul, integral_descend_eq_integral_map_quotientInversion Φ hΦ s hs,
    hsInt] at hW
  refine hW.symm.trans ?_
  ring

/-- **The trace of a window cut-off coefficient.** Under the hypotheses of
`integratedAction_window_coefficient`, for an admissible `π` the character of `π` at the window
cut-off `f` of the inverse coefficient of `(v, ℓ)` is `κ d⁻¹ ℓ(v)`. -/
theorem distribution_window_coefficient (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant]
    (η : Measure (Subgroup.center G)) [η.IsMulRightInvariant]
    {σ : Measure (QuotientIntegration.LeftQuotient (Subgroup.center G))}
    (hσ : IsCompatible (Subgroup.center G) μ η σ)
    [(Measure.map (quotientInversion (Subgroup.center G)) σ).IsInvInvariant]
    (π : _root_.Representation ℂ G V) (hπ : IsAdmissible π) {d : ℝ}
    (hd : IsCentralFormalDegree (Measure.map (quotientInversion (Subgroup.center G)) σ) π d)
    {U : Set G} (hU : MeasurableSet U) {κ : ℝ}
    (hκ : ∀ g : G, η.real {z | z.val * g ∈ U} = κ) (v : V) (ℓ : SmoothDual π)
    (f : SchwartzBruhat G) (hf : ∀ g, f g = U.indicator (fun x => ℓ.val (π x⁻¹ v)) g) :
    Character.distribution μ π hπ f = (κ : ℂ) * (d : ℂ)⁻¹ * ℓ.val v := by
  rw [Character.distribution_apply]
  have heq : Character.finiteRankIntegratedAction μ π hπ f =
      FiniteRankEnd.rankOne (((κ : ℂ) * (d : ℂ)⁻¹) • ℓ.val) v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    rw [FiniteRankEnd.rankOne_apply, Character.finiteRankIntegratedAction_coe,
      integratedAction_window_coefficient μ η hσ π hπ.1 hd hU hκ v ℓ f hf u,
      LinearMap.smul_apply, smul_eq_mul]
  rw [heq, FiniteRankEnd.trace_rankOne, LinearMap.smul_apply, smul_eq_mul]

end WindowCoefficient

section WindowMass

variable {H : Type uH} [Group H] [MeasurableSpace H] [MeasurableMul H]

/-- **Window masses.** For a surjective order `o : H → ℤ`, an integer `m > 0` and `j ∈ ℤ`, the
set of `a ∈ H` with `0 ≤ m o(a) + j < m` is the set where `o` takes the single value
`-⌊j / m⌋`, a left translate of the kernel of `o`; so every left invariant measure gives it the
mass of the kernel. -/
theorem measure_setOf_window_eq (η : Measure H) [η.IsMulLeftInvariant]
    (o : H →* Multiplicative ℤ) (ho : Function.Surjective o) {m : ℕ} (hm : 0 < m) (j : ℤ) :
    η {a | 0 ≤ (m : ℤ) * (o a).toAdd + j ∧ (m : ℤ) * (o a).toAdd + j < m} =
      η {a | (o a).toAdd = 0} := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  obtain ⟨a₀, ha₀⟩ := ho (Multiplicative.ofAdd (-(j / (m : ℤ))))
  have hset : {a | 0 ≤ (m : ℤ) * (o a).toAdd + j ∧ (m : ℤ) * (o a).toAdd + j < m} =
      (fun a => a₀⁻¹ * a) ⁻¹' {a | (o a).toAdd = 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, map_mul, map_inv, toAdd_mul, toAdd_inv, ha₀,
      toAdd_ofAdd]
    constructor
    · rintro ⟨h1, h2⟩
      have hq := ((Int.ediv_emod_unique (a := j) (r := (m : ℤ) * (o a).toAdd + j)
        (q := -(o a).toAdd) hm').mpr ⟨by ring, h1, h2⟩).1
      linarith
    · intro h
      have hq : j / (m : ℤ) = -(o a).toAdd := by linarith
      have he : j % (m : ℤ) = (m : ℤ) * (o a).toAdd + j := by
        rw [Int.emod_def, hq]
        ring
      exact ⟨he ▸ Int.emod_nonneg j hm'.ne', he ▸ Int.emod_lt_of_pos j hm'⟩
  rw [hset, measure_preimage_mul]

end WindowMass

end Langlands.Representation
