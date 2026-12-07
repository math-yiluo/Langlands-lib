import Langlands.Covering.GenuineBorelHolomorphicAverage
import Langlands.Covering.KazhdanPatterson.KPExceptionalBorelConstantTermLimit

/-! # The Borel constant term of a holomorphically continued normalized family -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open scoped Topology Manifold

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] [ContinuousMul E] [CompactSpace (AdeleQuotient K)]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

local notation "Pos" => Finset.univ.filter (fun q : Fin r × Fin r => Prod.fst q < Prod.snd q)

/-- Let `Φ` be a family of continuous functions on `E`, weakly holomorphic on a neighbourhood `W`
of `0` as a map to `C(E, ℂ)` with the compact-open topology, each `Φ ν` with `ν ∈ W` left
invariant under the rational upper unitriangular matrices. Let a family `Eis ν`, divided by the
product of the root factors `Λ q ν` over the positive roots `q`, agree with `Φ ν` eventually along
a nontrivial filter `L` finer than the neighbourhoods of `0`. Suppose that at `g` the Borel
constant term of `Eis ν` is eventually a Weyl sum `∑_w M w ν`, whose terms satisfy the hypotheses
of `KPExceptionalWeylSumLimit`, and whose longest term is `borelHeightCharacter (w₀ν) t · Iw ν`
with `(w₀ν)ᵢ = ν (w₀ i)`. If the normalized `Iw ν` tends to `Ĩ`, then the Borel constant term of
`Φ 0` at `g` is `Ĩ`. -/
abbrev KPExceptionalBorelConstantTermHolomorphic (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    Prop :=
  IsCovolumeOneAdeleHaar μ → Continuous l → IsCompatibleBorelLift U l →
  (∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val) →
  ∀ (L : Filter (Fin r → ℂ)), L.NeBot → L ≤ 𝓝 0 →
  ∀ (Λ : Fin r × Fin r → (Fin r → ℂ) → ℂ) (α : Fin r × Fin r → ℂ)
    (Eis : (Fin r → ℂ) → E → ℂ) (Φ : (Fin r → ℂ) → C(E, ℂ)) (W : Set (Fin r → ℂ)) (g : E)
    (t : Fin r → Ideles K) (Iw : (Fin r → ℂ) → ℂ) (Ĩ : ℂ)
    (M H : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ) (β : Equiv.Perm (Fin r) → ℂ),
    W ∈ 𝓝 0 → IsHolomorphicOn 𝓘(ℂ, Fin r → ℂ) Φ W →
    (∀ ν ∈ W, ∀ (a : upperUnipotent r K) (x : E),
      Φ ν (l (rationalUpperUnipotent a) * x) = Φ ν x) →
    (∀ᶠ ν in L, ∀ x : E, (∏ q ∈ Pos, Λ q ν)⁻¹ * Eis ν x = Φ ν x) →
    Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * Iw ν) L (𝓝 Ĩ) →
    (∀ q ∈ Pos, Tendsto (fun ν => (Λ q ν)⁻¹) L (𝓝 (α q))) →
    (∀ q : Fin r × Fin r, q.2.val = q.1.val + 1 → α q = 0) →
    (∀ w, Tendsto (H w) L (𝓝 (β w))) →
    (∀ᶠ ν in L, ∀ q ∈ Pos, Λ q ν ≠ 0) →
    (∀ᶠ ν in L, ∀ w, M w ν = (∏ q ∈ permutationInversions r w⁻¹, Λ q ν) * H w ν) →
    (∀ᶠ ν in L, borelConstantTerm U (Eis ν) g = ∑ w, M w ν) →
    (∀ᶠ ν in L, M Fin.revPerm ν = borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν) →
    borelConstantTerm U (Φ 0) g = Ĩ

theorem kpExceptionalBorelConstantTermHolomorphic (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    KPExceptionalBorelConstantTermHolomorphic U l μ := by
  intro hμ hc hl hlrat L hL hL0 Λ α Eis Φ W g t Iw Ĩ M H β hW hΦ hΦrat hEq hI hΛ hzero hH
    hnz hfac hct hlong
  have hweyl : Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * ∑ w, M w ν) L (𝓝 (β Fin.revPerm)) ∧
      Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * M Fin.revPerm ν) L (𝓝 (β Fin.revPerm)) :=
    kpExceptionalWeylSumLimit L Λ α M H β hΛ hzero hH hnz hfac
  have hF : ∀ᶠ ν in L, (fun x => (∏ q ∈ Pos, Λ q ν)⁻¹ * Eis ν x) = ⇑(Φ ν) := by
    filter_upwards [hEq] with ν hν
    exact funext hν
  have hBorel : Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * borelConstantTerm U (Eis ν) g) L
      (𝓝 (borelConstantTerm U (Φ 0) g)) := by
    refine (borelConstantTerm_holomorphicLimit.{u, v, 0} U l μ hμ hc hl hlrat
      (fun ν => Φ ν) W 0 hW hΦ hΦrat hL0 hF g).congr' (Eventually.of_forall fun ν => ?_)
    exact congrFun (borelConstantTerm_const_mul U _ (Eis ν)) g
  have hsum : Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * borelConstantTerm U (Eis ν) g) L
      (𝓝 (β Fin.revPerm)) := by
    refine hweyl.1.congr' ?_
    filter_upwards [hct] with ν hν
    rw [hν]
  have hheight : Tendsto (fun ν : Fin r → ℂ => borelHeightCharacter (fun i => ν (Fin.rev i)) t)
      L (𝓝 1) := by
    have hcont : Continuous
        (fun ν : Fin r → ℂ => borelHeightCharacter (fun i => ν (Fin.rev i)) t) :=
      (differentiable_borelHeightCharacter t).continuous.comp
        (continuous_pi fun i => continuous_apply (Fin.rev i))
    have h0 : borelHeightCharacter (fun i => (0 : Fin r → ℂ) (Fin.rev i)) t = 1 := by
      simp [borelHeightCharacter]
    exact (hcont.tendsto' 0 1 h0).mono_left hL0
  have hlongLim : Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * M Fin.revPerm ν) L (𝓝 (1 * Ĩ)) := by
    refine (hheight.mul hI).congr' ?_
    filter_upwards [hlong] with ν hν
    rw [hν]
    ring
  rw [one_mul] at hlongLim
  calc borelConstantTerm U (Φ 0) g = β Fin.revPerm := tendsto_nhds_unique hBorel hsum
    _ = Ĩ := tendsto_nhds_unique hweyl.2 hlongLim

end Langlands.KazhdanPatterson
