import Langlands.Representation.RealReductive.CartanLeviFamily
import Langlands.Representation.RealReductive.CayleyInducedCharacter
import Langlands.Representation.RealReductive.InducedCartanCharacterProof

/-! # A pointwise finite sum for induced characters on arbitrary θ-stable Cartans -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair.IsCartanLeviFamily

open MeasureTheory
open scoped Langlands.RealReductive Classical

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {J : Type v} [Fintype J] {k : J → R.maximalCompact} (hk : P.IsCartanLeviFamily 𝔥 k)

/-- The sum over the fixed family, with one term for every index even at points
where evaluations in the Levi become conjugate. -/
def cartanInducingSum (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    (y : R.cartanSubgroup 𝔥) : ℂ := ∑ j, P.inducingCharacterTerm Θδ ν (hk.point y j)

theorem continuousOn_cartanInducingSum (hR : R.IsConnectedRealPoints)
    {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {μM : Measure P.zeroLevi.zeroGroup} {χM : P.zeroLevi.splitComponent →* ℂˣ}
    {Θδ : P.zeroLevi.zeroGroup → ℂ} (hδ : IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ) :
    ContinuousOn (hk.cartanInducingSum Θδ ν) {y : R.cartanSubgroup 𝔥 | R.IsRegular (y : G)} := by
  have hi : Continuous (fun y : R.cartanSubgroup 𝔥 => (y : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc := P.continuousOn_inducingCharacterTerm (ν := ν) hR hδ
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hj : Continuous (fun y => hk.point y j) :=
    ((continuous_const.mul hi).mul continuous_const).subtype_mk _
  exact hc.comp hj.continuousOn (fun y hy => (R.isRegular_conjugate_iff (k j) (y : G)).mpr hy)

set_option maxHeartbeats 1600000 in
/-- The Weyl-normalized induced character is a fixed sum of inducing terms at every
regular point, whether or not this Cartan is itself contained in the Levi. -/
theorem inducedCartanCharacter_eq_sum (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan 𝔥) {δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} (hd : P.IsBasicData δ ν)
    {μM : Measure P.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : P.zeroLevi.splitComponent →* ℂˣ} {Θδ : P.zeroLevi.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ)
    {χ : R.splitComponent →* ℂˣ}
    (hχ : ∀ (a : R.splitComponent) (v : (P.normalizedInduction δ ν).Space),
      (P.normalizedInduction δ ν).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) (P.normalizedInduction δ ν) χ μ Θ)
    (b : R.cartanSubgroup 𝔥) (hb : R.IsRegular (b : G)) :
    (Real.sqrt |R.weylDiscriminant (b : G)| : ℂ) * Θ b = hk.cartanInducingSum Θδ ν b := by
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  have : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  let μH : Measure (R.cartanSubgroup 𝔥) := Measure.haar
  let U := {y : R.cartanSubgroup 𝔥 | R.IsRegular (y : G)}
  let F (y : R.cartanSubgroup 𝔥) := (Real.sqrt |R.weylDiscriminant (y : G)| : ℂ) * Θ y
  have hi : Continuous (fun y : R.cartanSubgroup 𝔥 => (y : G)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ho : IsOpen U := R.isOpen_regularSet.preimage hi
  have hf : ContinuousOn F U :=
    (Complex.continuous_ofReal.comp (R.continuous_weylDiscriminant.comp hi).abs.sqrt).continuousOn.mul
      (hΘ.1.comp continuous_subtype_val.continuousOn fun _ hy => hy)
  suffices hae : F =ᵐ[μH.restrict U] hk.cartanInducingSum Θδ ν from
    Measure.eqOn_open_of_ae_eq hae ho hf (hk.continuousOn_cartanInducingSum hR hδ) hb
  have hirr : δ.IsIrreducible := by
    rcases hd.2 with h | h
    · exact h.1
    · exact h.1.1
  have : Nontrivial δ.Space := hirr.1
  have := normalizedInductionNontrivial R hR P δ ν inferInstance
  have hχc := continuous_splitCharacter_of_nontrivial χ hχ
  have hI := connectedRealPointsInnerType _ _ R hR
  have ha : Θ =ᵐ[μ] P.inducedCharacter Θδ ν :=
    ae_eq_of_hasTraceOn hI (P.normalizedInduction δ ν) χ hχc μ
      (fun f hf => ⟨hΘ.2.1 f hf, hΘ.2.2 f hf⟩)
      (inducedCharacterDistribution R hR P δ ν hd μM inferInstance χM Θδ hδ χ hχ μ inferInstance)
  have hF := inducingCharacterTermInvariance R hR P δ μM inferInstance χM Θδ hδ ν
  have ht := ae_cartanSubgroup_of_ae_eq hR hh μ μH hΘ.1
    (fun g y => P.inducedCharacter_conj Θδ ν hR hF g y) ha
  apply (ae_restrict_iff' ho.measurableSet).mpr
  filter_upwards [ht, R.ae_centralizer_le_cartanSubgroup hR hh.1 μH] with y he hc hy
  change R.IsRegular (y : G) at hy
  obtain ⟨hs, hj⟩ := hk.representatives h₀ y hy hc
  have hD : (Real.sqrt |R.weylDiscriminant (y : G)| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hy))
  dsimp only [F, cartanInducingSum]
  rw [he hy, P.inducedCharacter_eq Θδ ν hF hy hs, ← mul_assoc, mul_inv_cancel₀ hD, one_mul,
    Finset.sum_image hj.injOn]

end Langlands.RealReductive.ParabolicPair.IsCartanLeviFamily
