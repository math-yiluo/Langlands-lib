import Langlands.Covering.GenuineBorelLimit
import Langlands.Covering.GenuineBorelFlatFamilies
import Langlands.Covering.KazhdanPatterson.KPExceptionalWeylSumLimit

/-! # The Borel constant term of a normalized limit at an exceptional point -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Covering.GenuineAutomorphic
open scoped Topology

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] [CompactSpace (AdeleQuotient K)]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The iterated Borel average commutes with multiplication by a constant. -/
theorem borelConstantTerm_const_mul (U : UnipotentLiftFamily p s) (c : ℂ) (φ : E → ℂ) :
    borelConstantTerm U (fun e => c * φ e) = fun e => c * borelConstantTerm U φ e := by
  unfold borelConstantTerm
  induction List.finRange r generalizing φ with
  | nil => rfl
  | cons k ks ih =>
    have hc : blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) (fun e => c * φ e) =
        fun e => c * blockUnipotentAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) φ e := by
      funext e
      simp only [blockUnipotentAverage, constantTermIntegrand]
      exact integral_const_mul c _
    simp only [List.foldl_cons]
    rw [hc]
    exact ih _

local notation "Pos" => Finset.univ.filter (fun q : Fin r × Fin r => Prod.fst q < Prod.snd q)

variable [ContinuousMul E]

/-- Let a family `Eis ν` of continuous functions, left invariant under the rational upper
unitriangular matrices, become locally uniformly convergent to `θ` after division by the product
of the root factors `Λ q ν` over the positive roots `q`, along a nontrivial filter `L` at `0`.
Suppose that at `g` the Borel constant term of `Eis ν` is eventually a Weyl sum `∑_w M w ν`, whose
terms satisfy the hypotheses of `KPExceptionalWeylSumLimit`, and whose longest term is
`borelHeightCharacter (w₀ν) t · Iw ν` with `(w₀ν)ᵢ = ν (w₀ i)`. If the normalized `Iw ν` tends to
`Ĩ`, then the Borel constant term of `θ` at `g` is `Ĩ`. -/
abbrev KPExceptionalBorelConstantTermLimit (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    Prop :=
  have := ‹ContinuousMul E›
  IsCovolumeOneAdeleHaar μ → Continuous l → IsCompatibleBorelLift U l →
  (∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val) →
  ∀ (L : Filter (Fin r → ℂ)), L.NeBot → L ≤ 𝓝 0 →
  ∀ (Λ : Fin r × Fin r → (Fin r → ℂ) → ℂ) (α : Fin r × Fin r → ℂ)
    (Eis : (Fin r → ℂ) → E → ℂ) (θ : E → ℂ) (g : E) (t : Fin r → Ideles K)
    (Iw : (Fin r → ℂ) → ℂ) (Ĩ : ℂ) (M H : Equiv.Perm (Fin r) → (Fin r → ℂ) → ℂ)
    (β : Equiv.Perm (Fin r) → ℂ),
    (∀ᶠ ν in L, Continuous (Eis ν) ∧
      ∀ (a : upperUnipotent r K) (x : E), Eis ν (l (rationalUpperUnipotent a) * x) = Eis ν x) →
    Continuous θ →
    (∀ (a : upperUnipotent r K) (x : E), θ (l (rationalUpperUnipotent a) * x) = θ x) →
    TendstoLocallyUniformly (fun ν x => (∏ q ∈ Pos, Λ q ν)⁻¹ * Eis ν x) θ L →
    Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * Iw ν) L (𝓝 Ĩ) →
    (∀ q ∈ Pos, Tendsto (fun ν => (Λ q ν)⁻¹) L (𝓝 (α q))) →
    (∀ q : Fin r × Fin r, q.2.val = q.1.val + 1 → α q = 0) →
    (∀ w, Tendsto (H w) L (𝓝 (β w))) →
    (∀ᶠ ν in L, ∀ q ∈ Pos, Λ q ν ≠ 0) →
    (∀ᶠ ν in L, ∀ w, M w ν = (∏ q ∈ permutationInversions r w⁻¹, Λ q ν) * H w ν) →
    (∀ᶠ ν in L, borelConstantTerm U (Eis ν) g = ∑ w, M w ν) →
    (∀ᶠ ν in L, M Fin.revPerm ν = borelHeightCharacter (fun i => ν (Fin.rev i)) t * Iw ν) →
    borelConstantTerm U θ g = Ĩ

theorem kpExceptionalBorelConstantTermLimit (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    KPExceptionalBorelConstantTermLimit U l μ := by
  intro hμ hc hl hlrat L hL hL0 Λ α Eis θ g t Iw Ĩ M H β hEis hθ hθrat hlim hI hΛ hzero hH hnz
    hfac hct hlong
  have := hL
  have hweyl : Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * ∑ w, M w ν) L (𝓝 (β Fin.revPerm)) ∧
      Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * M Fin.revPerm ν) L (𝓝 (β Fin.revPerm)) :=
    kpExceptionalWeylSumLimit L Λ α M H β hΛ hzero hH hnz hfac
  have hF : ∀ᶠ ν in L, Continuous (fun x => (∏ q ∈ Pos, Λ q ν)⁻¹ * Eis ν x) ∧
      ∀ (a : upperUnipotent r K) (x : E),
        (∏ q ∈ Pos, Λ q ν)⁻¹ * Eis ν (l (rationalUpperUnipotent a) * x) =
          (∏ q ∈ Pos, Λ q ν)⁻¹ * Eis ν x := by
    filter_upwards [hEis] with ν hν
    exact ⟨continuous_const.mul hν.1, fun a x => by rw [hν.2]⟩
  have hBorel : Tendsto (fun ν => (∏ q ∈ Pos, Λ q ν)⁻¹ * borelConstantTerm U (Eis ν) g) L
      (𝓝 (borelConstantTerm U θ g)) := by
    refine (tendsto_borelConstantTerm_of_tendstoLocallyUniformly U l μ hμ hc hl hlrat hF hθ
      hθrat hlim g).congr' (Eventually.of_forall fun ν => ?_)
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
  calc borelConstantTerm U θ g = β Fin.revPerm := tendsto_nhds_unique hBorel hsum
    _ = Ĩ := tendsto_nhds_unique hweyl.2 hlongLim

end Langlands.KazhdanPatterson
