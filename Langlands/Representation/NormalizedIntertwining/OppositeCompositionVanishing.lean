import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.Representation.NormalizedIntertwining.PresentationComparison
import Langlands.Representation.Schur.RationalPoints

/-!
# Vanishing of an opposite composition

A rational endomorphism of an induced family is scalar at every regular value
if the family is irreducible on a nonempty open set. In particular a composite
of opposite rational intertwiners vanishes at a regular point where the second
map is not surjective.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B}

private theorem RationalFamily.endomorphism_value_eq_zero
    (P : RationalFamily π π id id) {U : Set (Fin B.length → ℂ)} (hU : IsOpen U)
    (hne : U.Nonempty) (hirr : ∀ t ∈ U, letI := T.topology; (induced T B π t).IsIrreducible)
    (s : Fin B.length → ℂ) (hns : ¬ Function.Surjective (P.value s)) :
    P.value s = 0 := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := T.generalLinearSecondCountableTopology N
  obtain ⟨x, hx⟩ := not_forall.mp hns
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ⟨0, map_zero _⟩
  let z : CompactChart T B π := compactRestriction x
  have hz : z ≠ 0 := fun h =>
    hx0 (compactRestriction_injective s (h.trans (map_zero _).symm))
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hz
  let c (t : Fin B.length → ℂ) : ℂ := ℓ (P.chartNumerator (parameterPoint T t) z)
  have hc : IsEntire c := P.analyticOnNhd_chartNumerator z ℓ
  have hscalar : ∀ t ∈ U, ∀ v : induced T B π t,
      P.chartNumerator (parameterPoint T t) (compactRestriction v) =
        c t • compactRestriction v := by
    intro t ht v
    obtain ⟨a, ha, _⟩ := Schur.separableSmooth_scalarEndomorphism
      (induced T B π t).representation (induced T B π t).isSmooth (hirr t ht) (P.num t)
    have hchart (w : induced T B π t) :
        P.chartNumerator (parameterPoint T t) (compactRestriction w) =
          a • compactRestriction w := by
      rw [← P.chart, ha]
      change compactRestriction (a • w) = a • compactRestriction w
      exact map_smul (compactRestriction (π := π) (s := t)) a w
    have hz' : compactRestriction (extendParameterEquiv π s t x) = z :=
      compactRestriction_extendParameterEquiv s t x
    have ha' : c t = a := by
      unfold c
      rw [← hz', hchart, map_smul, hz', hℓ, smul_eq_mul, mul_one]
    exact (hchart v).trans (congrArg (· • compactRestriction v) ha'.symm)
  have hnum : P.num s = c s • Representation.IntertwiningMap.id (induced T B π s).representation := by
    ext v
    apply compactRestriction_injective s
    let w : CompactChart T B π := compactRestriction v
    have hE : IsEntireFamily (fun t => P.chartNumerator (parameterPoint T t) w - c t • w) :=
      (P.isEntireFamily_chartNumerator w).sub ((IsEntireFamily.const w).smul hc)
    have hz' := hE.eq_zero_of_eqOn_open hU hne (fun t ht => by
      have hv : compactRestriction (extendParameterEquiv π s t v) = w :=
        compactRestriction_extendParameterEquiv s t v
      rw [← hv, hscalar t ht, sub_self]) s
    change compactRestriction (P.num s v) = compactRestriction (c s • v)
    rw [P.chart]
    exact (sub_eq_zero.mp hz').trans
      (map_smul (compactRestriction (π := π) (s := s)) (c s) v).symm
  let d := (P.denAt s)⁻¹ * c s
  have hv : P.value s = d • Representation.IntertwiningMap.id (induced T B π s).representation := by
    change (P.denAt s)⁻¹ • P.num s = _
    rw [hnum, smul_smul]
  have hd : d = 0 := by
    by_contra hd
    apply hx
    refine ⟨d⁻¹ • x, ?_⟩
    rw [hv]
    change d • (d⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  rw [hv, hd, zero_smul]

/-- Opposite rational intertwiners have zero composite at a regular point if the
source is generically irreducible and the reverse value fails to be surjective. -/
def OppositeCompositionVanishing : Prop :=
  ∀ (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, uV} T B)
    (σ τ : Equiv.Perm (Fin B.length)) (_h : τ * σ = 1)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (R : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ))
    (U : Set (Fin B.length → ℂ)),
    IsOpen U → U.Nonempty →
    (∀ t ∈ U, letI := T.topology; (induced T B π t).IsIrreducible) →
    ∀ s, P.IsRegularAt s → R.IsRegularAt (permutedParameter σ s) →
      (¬ Function.Surjective (R.value (permutedParameter σ s))) →
      (R.value (permutedParameter σ s)).comp (P.value s) = 0

set_option maxHeartbeats 3000000 in
theorem oppositeCompositionVanishing : OppositeCompositionVanishing.{uF, uV} T := by
  intro N B π σ τ h P R U hU hne hirr s hP hR hns
  let hr : ∃ t, P.denAt t * R.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hP hR⟩
  let Q := P.compose R hr
  have hcomp := P.compose_value R hr s
  have hn : ¬ Function.Surjective (Q.value s) := by
    change ¬ Function.Surjective ((P.compose R hr).value s)
    rw [hcomp]
    intro hsurj
    apply hns
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨P.value s x, hx⟩
  have hzero (ω : Equiv.Perm (Fin B.length)) (hω : ω = 1)
      (H : RationalFamily π (permutedBlocks ω π) id (permutedParameter ω))
      (hH : ¬ Function.Surjective (H.value s)) : H.value s = 0 := by
    subst ω
    exact RationalFamily.endomorphism_value_eq_zero T H hU hne hirr s hH
  exact hcomp.symm.trans (hzero (τ * σ) h Q hn)

end Langlands.NormalizedIntertwining
