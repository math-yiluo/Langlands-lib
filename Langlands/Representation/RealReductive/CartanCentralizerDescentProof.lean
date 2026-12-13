import Langlands.Representation.RealReductive.CartanDescentSmooth
import Langlands.Representation.RealReductive.CartanDescentFormula
import Langlands.Representation.RealReductive.CartanOrbitalContinuity
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.InnerTypeConnectedProof

/-! # Descent of two Cartan orbital integrals to a connected centralizer -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology Filter Set Langlands.QuotientIntegration
open scoped ContDiff

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace RealReductiveGroup

open private zeroExpStructure zeroRangeEquiv from Langlands.Representation.RealReductive.Schwartz

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {s : R.zeroGroup}

private theorem descent_regular_reps (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    {y : R.zeroGroup} (hy : y ∈ R.cartanSubgroup h) (hr : R.IsRegular (y : G))
    {f : R.zeroGroup → ℂ} (hfs : HasCompactSupport f) :
    ∃ K : Set R.zeroGroup, IsCompact K ∧ ∀ x : R.zeroGroup, f (x⁻¹ * y * x) ≠ 0 →
      ∃ k ∈ K, x * k⁻¹ ∈ R.cartanSubgroup h := by
  let := R.locallyCompactSpace_zeroGroup
  let t : R.cartanSubgroup h := ⟨y,hy⟩
  obtain ⟨B,hB,hb⟩ := R.exists_isCompact_cartanConjOrbit_support hR hh
    (isCompact_singleton (x := t)) (by rintro _ rfl; exact hr) hfs
  obtain ⟨K,hK,hKB⟩ := leftQuotient_exists_isCompact_image _ (R.isClosed_cartanSubgroup h) hB
  refine ⟨K,hK,fun x hx => ?_⟩
  have he := hb t (mem_singleton _) (Quotient.mk _ x) (by
    rw [R.cartanConjOrbit_mk]
    exact subset_tsupport f hx)
  rw [← hKB] at he
  obtain ⟨k,hk,hkx⟩ := he
  exact ⟨k,hk,QuotientGroup.rightRel_apply.mp (Quotient.exact hkx)⟩

variable (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (δ : Measure (R.cartanDescentGroup s)) [δ.IsHaarMeasure] [δ.IsMulRightInvariant]

private theorem descent_weight (ha : Commute (R.descentVal s) (R.dagger (R.descentVal s)))
    {f : R.zeroGroup → ℂ} (hfs : HasCompactSupport f) :
    ∃ w : R.zeroGroup → ℂ, Continuous w ∧ HasCompactSupport w ∧
      ∀ᶠ y in 𝓝 s, Commute s y → ∀ x : R.zeroGroup, f (x⁻¹ * y * x) ≠ 0 →
        (∫ l : R.cartanDescentGroup s, w (l.val * x) ∂δ) = 1 := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  obtain ⟨B,hB,hb⟩ := R.compact_descent_conjugators ha hfs
  obtain ⟨w,hw,hws,_,hn⟩ := exists_descent_weight (j := (R.cartanDescentGroup s).subtype)
    (R.isClosed_cartanDescentGroup s).isClosedEmbedding_subtypeVal δ hB
  refine ⟨fun x => (w x : ℂ), Complex.continuous_ofReal.comp hw,
    hws.comp_left Complex.ofReal_zero, ?_⟩
  filter_upwards [hb] with y hy
  intro hc x hx
  rw [integral_complex_ofReal, Complex.ofReal_eq_one]
  apply hn x
  rw [Subgroup.range_subtype]
  exact hy hc x (subset_tsupport f hx)

set_option maxHeartbeats 600000 in
private theorem descent_one_cartan (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (hs : s ∈ R.cartanSubgroup h) (α : Measure (R.cartanSubgroup h))
    [α.IsHaarMeasure] [α.IsMulRightInvariant] {ν : Measure (LeftQuotient (R.cartanSubgroup h))}
    (hν : IsCompatible (R.cartanSubgroup h) μ α ν) :
    ∃ η : Measure (LeftQuotient (R.cartanDescentSubgroup s h)), R.IsCartanDescentMeasure s h η ∧
      ∀ f w : R.zeroGroup → ℂ, R.IsSmoothOnZeroGroup f → HasCompactSupport f →
        Continuous w → HasCompactSupport w →
        (∀ᶠ y in 𝓝 s, Commute s y → ∀ x : R.zeroGroup, f (x⁻¹ * y * x) ≠ 0 →
          (∫ l : R.cartanDescentGroup s, w (l.val * x) ∂δ) = 1) →
        ∀ F : A → ℂ, (∀ᶠ X : R.zeroGroupLieAlgebra in 𝓝 0, ∀ l : R.cartanDescentGroup s,
          F (R.zeroAd (l : R.zeroGroup)⁻¹ X : A) =
            ∫ x, w x * f (((l : R.zeroGroup) * x)⁻¹ * (s * R.zeroGroupExp X) *
              ((l : R.zeroGroup) * x)) ∂μ) →
        ∀ᶠ Y : R.cartanZeroLieAlgebra h in 𝓝 0,
          R.IsRegular ((s * R.cartanZeroExp h Y : R.zeroGroup) : G) →
          cartanOrbitalIntegral h ν (s * R.cartanZeroExp h Y) f =
            R.cartanDescentIntegral s h η Y F := by
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  obtain ⟨η,hη,hi⟩ := exists_descent_quotient (R.isClosed_cartanSubgroup h)
    (R.isClosed_cartanDescentGroup s) μ α δ hν (fun _ _ => R.commute_of_mem_cartanSubgroup hR hh.1)
    (R.compact_reps_cartan_descent hR hh hs)
  refine ⟨η,hη,?_⟩
  intro f w hf hfs hw hws hn F hF
  let i : R.cartanZeroLieAlgebra h →ₗ[ℝ] R.zeroGroupLieAlgebra := Submodule.inclusion inf_le_right
  have ht : Tendsto i (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using i.continuous_of_finiteDimensional.tendsto 0
  have he : Continuous R.zeroGroupExp :=
    (zeroRangeEquiv R).symm.continuous.comp (zeroExpStructure R).continuous_expG
  have h0 : R.zeroGroupExp 0 = 1 := by
    apply (zeroRangeEquiv R).injective
    rw [R.zeroRangeEquiv_zeroGroupExp, map_one, (zeroExpStructure R).expG_zero]
  have hy : Tendsto (fun Y => s * R.cartanZeroExp h Y) (𝓝 0) (𝓝 s) := by
    have ht' := (tendsto_const_nhds (x := s)).mul ((he.tendsto 0).comp ht)
    rw [h0,mul_one] at ht'
    exact ht'
  filter_upwards [ht.eventually hF,hy.eventually hn] with Y heq hn'
  intro hr
  let y := s * R.cartanZeroExp h Y
  have hmem : y ∈ R.cartanSubgroup h :=
    (R.cartanSubgroup h).mul_mem hs (R.cartanZeroExpToSubgroup hR hh.1 Y).property
  have hc : R.cartanSubgroup h ≤ Subgroup.centralizer ({y} : Set R.zeroGroup) :=
    fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR hh.1 hx hmem).eq
  let P := fun x : R.zeroGroup => f (x⁻¹ * y * x)
  have hp : Continuous P := (IsSmoothOnZeroGroup.continuous R hf).comp
    ((continuous_inv.mul continuous_const).mul continuous_id)
  have hform := hi P hp (conj_left_mul_of_mem_centralizer hc f)
    (R.descent_regular_reps hR hh.1 hmem hr hfs) w hw hws
    (hn' (R.commute_of_mem_cartanSubgroup hR hh.1 hs hmem))
  change cartanOrbitalIntegral h ν y f = _
  unfold cartanOrbitalIntegral centralizingOrbitFunction
  rw [dite_eq_left hc]
  refine hform.trans (integral_congr_ae (Eventually.of_forall fun q => ?_))
  dsimp only
  rw [R.coe_adjoint_apply, coe_cartanZeroToCartan]
  have hval := heq q.out
  rw [R.coe_zeroAd] at hval
  exact hval.symm

end RealReductiveGroup

open RealReductiveGroup

/-- The two Cartans through a common element use a single descended test. -/
theorem cartanCentralizerDescent : CartanCentralizerDescentStatement.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R hR h h' hh hh' s hs hs' μ _ α _ _ ν α' _ _ ν' hν hν'
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace (R.cartanDescentGroup s) := (R.isClosed_cartanDescentGroup s).locallyCompactSpace
  let δ : Measure (R.cartanDescentGroup s) := Measure.haar
  have ha := R.normal_of_mem_cartan hh hs
  have : δ.IsMulRightInvariant := R.isMulRightInvariant_descent (connectedRealPointsInnerType A G R hR) ha δ
  obtain ⟨η,hη,h1⟩ := R.descent_one_cartan μ δ hR hh hs α hν
  obtain ⟨η',hη',h2⟩ := R.descent_one_cartan μ δ hR hh' hs' α' hν'
  refine ⟨η,η',hη,hη',fun f hf hfs => ?_⟩
  obtain ⟨w,hw,hws,hn⟩ := R.descent_weight δ ha hfs
  obtain ⟨F,hF,hFs,he⟩ := R.exists_descent_test μ s hw hws hf hfs
  exact ⟨F,hF,hFs,h1 f w hf hfs hw hws hn F he,h2 f w hf hfs hw hws hn F he⟩

end Langlands.RealReductive
