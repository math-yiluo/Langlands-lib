import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Representation.RealReductive.CartanWeylCharacterPairing
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.CuspidalCartanMoment
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.RegularCompactCartanAdjoint

/-! # The normalization of elliptic moments in Weyl integration -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Set
open scoped Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

/-- The compact Cartan and its version in the norm-one group coincide for a connected group. -/
def compactCartanInclusionEquiv (h𝔱 : R.IsCompactCartan 𝔱) :
    R.compactCartanSubgroup 𝔱 ≃ₜ* R.cartanSubgroup 𝔱 where
  toFun := R.compactCartanInclusion h𝔱
  invFun := fun b => ⟨b, by rw [connectedComponentOfOne_eq_top]; trivial, b.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := map_mul _
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Every element of the norm-one Cartan commutes with the entire subgroup. -/
theorem cartanSubgroup_le_centralizer_of_compactCartan (h𝔱 : R.IsCompactCartan 𝔱)
    (t : R.cartanSubgroup 𝔱) : R.cartanSubgroup 𝔱 ≤ Subgroup.centralizer {(t : R.zeroGroup)} := by
  obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 h𝔱 ((R.compactCartanInclusionEquiv h𝔱).symm t)
  change R.exp X = (t : G) at hX
  intro x hx
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  apply Subtype.ext
  have he := R.exp_adjoint_eq (x : G) X
  rw [R.mem_cartanSubgroup.mp hx X X.property, hX] at he
  exact (eq_mul_inv_iff_mul_eq.mp he).symm

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]

/-- Probability normalization on the Cartan removes the quotient volume factor. -/
theorem cartanOrbitalIntegral_eq_integral_of_probability (h𝔱 : R.IsCompactCartan 𝔱)
    {η : Measure (R.cartanSubgroup 𝔱)} [IsProbabilityMeasure η] [IsMulRightInvariant η]
    {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔱))}
    (hν : IsCompatible (R.cartanSubgroup 𝔱) μ η ν) (t : R.cartanSubgroup 𝔱)
    {f : R.zeroGroup → ℂ} (hf : Continuous f) :
    cartanOrbitalIntegral 𝔱 ν t f = ∫ x, f (x⁻¹ * (t : R.zeroGroup) * x) ∂μ := by
  let : T2Space G := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have hn : IsNormalizingFunction (R.cartanSubgroup 𝔱) η 1 :=
    ⟨measurable_one, fun _ => by simp⟩
  have hc := R.cartanSubgroup_le_centralizer_of_compactCartan h𝔱 t
  have hm : Measurable (fun x : R.zeroGroup => f (x⁻¹ * (t : R.zeroGroup) * x)) :=
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)).measurable
  unfold cartanOrbitalIntegral centralizingOrbitFunction
  rw [dite_eq_left hc, hν.integral_descend_eq (R.isClosed_cartanSubgroup 𝔱) hn _ hm]
  simp

variable [MeasurableSpace (R.compactCartanSubgroup 𝔱)] [BorelSpace (R.compactCartanSubgroup 𝔱)]
    {τ : Measure (R.compactCartanSubgroup 𝔱)} [IsProbabilityMeasure τ]

/-- The Cartan moment as the numerator of the contribution of the compact Cartan
in Weyl integration. No conjugacy invariance of `Θ` is required. -/
theorem cartanMoment_eq_quotient (h : R.zeroGroup = ⊤) (h𝔱 : R.IsCompactCartan 𝔱)
    [IsMulRightInvariant (τ.map (R.compactCartanInclusionEquiv h𝔱))]
    {ν : Measure (LeftQuotient (R.cartanSubgroup 𝔱))}
    (hν : IsCompatible (R.cartanSubgroup 𝔱) μ (τ.map (R.compactCartanInclusionEquiv h𝔱)) ν)
    {f : G → ℂ} (hf : Continuous f) (Θ : R.zeroGroup → ℂ) :
    R.cartanMoment h 𝔱 μ τ f Θ =
      ∫ t : R.cartanSubgroup 𝔱,
        ((|R.weylDiscriminant (t : G)| : ℝ) : ℂ) *
          cartanOrbitalIntegral 𝔱 ν (t : R.zeroGroup) (fun g => f g) * Θ t
        ∂(τ.map (R.compactCartanInclusionEquiv h𝔱)) := by
  let e := R.compactCartanInclusionEquiv h𝔱
  have emb : MeasurableEmbedding (R.compactCartanInclusionEquiv h𝔱) := e.toHomeomorph.measurableEmbedding
  have : IsProbabilityMeasure (τ.map (R.compactCartanInclusionEquiv h𝔱)) :=
    ⟨by rw [Measure.map_apply emb.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [emb.integral_map]
  have hm : MeasurableSet {t : R.compactCartanSubgroup 𝔱 | R.IsRegular (t : G)} :=
    (R.isOpen_regularSet.preimage continuous_subtype_val).measurableSet
  unfold cartanMoment
  rw [← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : R.IsRegular (t : G)
  · rw [indicator_of_mem ht, R.cartanOrbitalIntegral_eq_integral_of_probability h𝔱 hν _
      (f := fun g => f g) (hf.comp continuous_subtype_val)]
    exact mul_right_comm _ _ _
  · have hz : R.weylDiscriminant (t : G) = 0 := not_not.mp ht
    rw [indicator_of_notMem ht]
    change (0 : ℂ) = ((|R.weylDiscriminant (t : G)| : ℝ) : ℂ) * _ * _
    simp [hz]

/-- The probability-normalized moment equals the regular compact Cartan contribution
multiplied by the order of the real Weyl group, in inverse-factor form. -/
theorem setIntegral_cartanRegularConjugates_eq_inv_mul_cartanMoment
    (hR : R.IsConnectedRealPoints) (h : R.zeroGroup = ⊤) (h𝔱 : R.IsCompactCartan 𝔱)
    [τ.IsHaarMeasure] {π : HilbertRepresentation.{v,w} G} {χ : R.splitComponent →* ℂˣ}
    {Θ : R.zeroGroup → ℂ} (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction (R := R) π χ μ Θ)
    {f : G → ℂ} (hf : Continuous f) (hInt : Integrable (fun g : R.zeroGroup => f g * Θ g) μ) :
    (∫ g in R.cartanRegularConjugates 𝔱, f (g : G) * Θ g ∂μ) =
      (Nat.card (R.cartanWeylGroup 𝔱) : ℂ)⁻¹ * R.cartanMoment h 𝔱 μ τ f Θ := by
  obtain rfl := BorelSpace.measurable_eq (α := R.zeroGroup)
  let H := R.cartanSubgroup 𝔱
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔱
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar
    (connectedRealPointsInnerType A G R hR) μ
  let η := τ.map (R.compactCartanInclusionEquiv h𝔱)
  have : η.IsHaarMeasure := (R.compactCartanInclusionEquiv h𝔱).isHaarMeasure_map τ
  have : IsMulRightInvariant η := ⟨fun g => by
    have he : (fun x : H => x * g) = fun x => g * x := funext fun x =>
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp
        (R.cartanSubgroup_le_centralizer_of_compactCartan h𝔱 g x.2))
    rw [he, map_mul_left_eq_self]⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hHc μ η
  rw [setIntegral_cartanRegularConjugates_mul_regularCharacter hR h𝔱.isThetaStableCartan
    hχ hΘ hν hInt, R.cartanMoment_eq_quotient h h𝔱 hν hf Θ]

end Langlands.RealReductive.RealReductiveGroup
