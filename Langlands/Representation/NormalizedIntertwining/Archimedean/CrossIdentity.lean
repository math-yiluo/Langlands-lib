import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity

/-!
# The identity theorem for archimedean meromorphic families

Two meromorphic presentations `P`, `Q` of families of maps `I(π, θ t) → I(π', θ' t)` that agree
after clearing denominators, `P.den t • Q.num t = Q.den t • P.num t`, on a nonempty open set
of parameters agree after clearing denominators at every parameter. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

namespace MeromorphicFamily

variable {ι : Type} [Fintype ι] {B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- On compact pictures, `c • P.num t` acts through `c • P.chartNumerator t`. -/
theorem compactRestriction_smul_num (P : MeromorphicFamily π π' θ θ') (c : ℂ) (t : ι → ℂ)
    (f : inducedKFinite π (θ t)) :
    compactRestriction ((c • P.num t).1 f) = c • P.chartNumerator t (compactRestriction f) := by
  change compactRestriction (c • (P.num t).1 f) = _
  rw [map_smul, P.chart]

/-- The cross identity of two presentations on compact pictures: if
`P.den t • Q.num t = Q.den t • P.num t` on a nonempty open set `U`, then for every function
`φ` in the compact picture of some `I(π, θ t₁)` the chart numerators satisfy
`P.den t • Q.chartNumerator t φ = Q.den t • P.chartNumerator t φ` at every `t`. -/
theorem chart_cross_eq_of_eqOn_open (P Q : MeromorphicFamily π π' θ θ') {U : Set (ι → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ t ∈ U, P.den t • Q.num t = Q.den t • P.num t) {t₁ : ι → ℂ}
    (f₁ : inducedKFinite π (θ t₁)) (t : ι → ℂ) :
    P.den t • Q.chartNumerator t (compactRestriction f₁) =
      Q.den t • P.chartNumerator t (compactRestriction f₁) := by
  set φ := compactRestriction f₁
  funext k m
  let G : (ι → ℂ) → ℂ := fun z =>
    P.den z * Q.chartNumerator z φ k m - Q.den z * P.chartNumerator z φ k m
  have hG : Differentiable ℂ G :=
    (P.den_differentiable.mul (Q.chartNumerator_differentiable φ k m)).sub
      (Q.den_differentiable.mul (P.chartNumerator_differentiable φ k m))
  have hGU : ∀ z ∈ U, G z = 0 := by
    intro z hz
    have hφ : compactRestriction (changeExponents B π (θ t₁) (θ z) f₁) = φ :=
      compactRestriction_changeExponents B π (θ t₁) (θ z) f₁
    have hcr := congrArg
      (fun A : InducedMap π (θ z) π' (θ' z) =>
        compactRestriction (A.1 (changeExponents B π (θ t₁) (θ z) f₁))) (h z hz)
    simp only [compactRestriction_smul_num, hφ] at hcr
    have hkm := congrFun (congrFun hcr k) m
    simp only [Pi.smul_apply, smul_eq_mul] at hkm
    simp only [G, hkm, sub_self]
  have hG0 : G t = 0 := by
    by_contra hne0
    obtain ⟨z, hzU, hz⟩ :=
      (dense_ne_zero_of_differentiable hG ⟨t, hne0⟩).inter_open_nonempty U hU hne
    exact hz (hGU z hzU)
  have := sub_eq_zero.mp hG0
  simpa only [Pi.smul_apply, smul_eq_mul] using this

/-- **The identity theorem for meromorphic families.** If two presentations `P`, `Q` of families
of maps `I(π, θ t) → I(π', θ' t)` satisfy `P.den t • Q.num t = Q.den t • P.num t` for every `t`
in a nonempty open set `U ⊆ ℂ^ι`, then they satisfy it for every `t`. -/
theorem cross_eq_of_eqOn_open (P Q : MeromorphicFamily π π' θ θ') {U : Set (ι → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ t ∈ U, P.den t • Q.num t = Q.den t • P.num t) (t : ι → ℂ) :
    P.den t • Q.num t = Q.den t • P.num t := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (θ' t)
  rw [compactRestriction_smul_num, compactRestriction_smul_num]
  exact chart_cross_eq_of_eqOn_open P Q hU hne h f t

end MeromorphicFamily

end Langlands.NormalizedIntertwining.Archimedean
