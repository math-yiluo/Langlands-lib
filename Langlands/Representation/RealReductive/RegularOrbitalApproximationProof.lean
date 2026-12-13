import Langlands.Representation.RealReductive.CartanOrbitalApproximateIdentity
import Langlands.Representation.RealReductive.CartanOrbitalConvergence
import Langlands.Representation.RealReductive.CompactCartanApproximateIdentityLimit
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.RegularOrbitalApproximationStatement

/-! # Smooth invariant approximations of regular orbital integrals -/

noncomputable section

open Filter Function Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory
  MeasureTheory.Measure Set Topology
open scoped ContDiff ENNReal Langlands.RealReductive Manifold

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Clozel–Labesse's smooth approximation theorem for regular orbital integrals, with
the ambient and compact limits normalized by the supplied centralizer Haar measure. -/
theorem regularOrbitalApproximation : RegularOrbitalApproximationStatement R := by
  intro hR hconn hTop hEll μ hμ γ hγ m
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  let := R.expChartedSpace
  let : ConnectedSpace G := hconn
  let : ConnectedSpace R.zeroGroup :=
    (R.fullSliceEquiv hTop).toHomeomorph.connectedSpace_iff.mpr hconn
  let : μ.IsHaarMeasure := hμ
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let h := R.fixedSubalgebra (γ : G)
  let H := R.cartanSubgroup h
  obtain ⟨hh, hγH, -, -, -⟩ := (cartanSubgroupStatement A G R hR).2.2.1.2.2 γ hγ
  let t : H := ⟨γ, hγH⟩
  have ht : R.IsRegular (t : G) := hγ
  have hH := R.isClosed_cartanSubgroup h
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : T2Space (LeftQuotient H) := leftQuotient_t2Space H hH
  let : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  let : SecondCountableTopology (LeftQuotient H) := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let μH : Measure H := haar
  have hInner := connectedRealPointsInnerType A G R hR
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_zeroGroup_haar hInner μ
  let : μH.IsMulRightInvariant := R.isMulRightInvariant_cartanSubgroup_haar hR hh μH
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μ μH
  let : ν.Regular := hν.regular
  obtain ⟨b, hb, hb₀, hbC, hbReg, hb1, hbShrinks⟩ := R.exists_cartanOrbitalApproximateIdentity ht μH
  obtain ⟨c, hc₀, hcTop, hMass, hOrb⟩ := R.exists_cartanOrbital_normalization hR hh ht μ m μH ν hν
  have hc : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hc₀, hcTop⟩)
  let a : ℂ := (c.toReal : ℂ)⁻¹
  let i : G → R.zeroGroup := fun g => ⟨g, hTop.symm ▸ Subgroup.mem_top g⟩
  let iK : R.maximalCompact → R.zeroGroup := fun k => ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
  let ϕ (n : ℕ) (g : G) : ℂ := a * (R.cartanFiberSum hR hh (b n) (i g) : ℂ)
  have hbCont (n : ℕ) : Continuous (b n) := (hb n).continuous
  have hPair {X : Type v} [MeasurableSpace X] (ξ : Measure X) (j : X → R.zeroGroup)
      (F : X → ℂ) (n : ℕ) :
      (∫ x, F x * ϕ n (j x : G) ∂ξ) =
        a * ∫ x, F x * (R.cartanFiberSum hR hh (b n) (j x) : ℂ) ∂ξ := by
    have hij (x : X) : i (j x : G) = j x := Subtype.ext rfl
    simp only [ϕ, hij, mul_left_comm _ a, integral_const_mul]
  refine ⟨ϕ, ?_, ?_, ?_, ?_⟩
  · intro n
    have h := R.contMDiff_cartanFiberSum hR hh hTop (hb n) (hbC n) (hbReg n)
    simpa only [ϕ, i, Function.comp_def, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, Complex.real_smul, mul_comm] using
      ((ContinuousLinearMap.id ℝ ℝ).smulRight a).contMDiff.comp h
  · intro F hF hFC hZero n
    have hF' : Continuous (fun x : R.zeroGroup => F x) := hF.continuous.comp continuous_subtype_val
    have hFC' : HasCompactSupport (fun x : R.zeroGroup => F x) :=
      hFC.comp_isClosedEmbedding R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal
    rw [show (∫ x : R.zeroGroup, F x * ϕ n x ∂μ) = _ from
      hPair μ id (fun x : R.zeroGroup => F x) n]
    simp only [id_eq, R.integral_mul_cartanFiberSum_eq_zero_of_orbitalIntegralOn μ μH ν hν hR hh
      (hbCont n) (hbC n) (hbReg n) hF' hFC' hZero, mul_zero]
  · intro F hF hFC
    have hF' : Continuous (fun x : R.zeroGroup => F x) := hF.continuous.comp continuous_subtype_val
    have hFC' : HasCompactSupport (fun x : R.zeroGroup => F x) :=
      hFC.comp_isClosedEmbedding R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal
    have hLim := R.tendsto_integral_mul_cartanFiberSum μ μH ν hν hR hh ht hbCont hb₀
      hbC hbReg hb1 hbShrinks hF' hFC'
    have h := (tendsto_const_nhds (x := a)).mul hLim
    rw [hOrb _ hF', ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h
    exact h.congr' (Eventually.of_forall fun n => (hPair μ id (fun x : R.zeroGroup => F x) n).symm)
  · intro φ hφ hφInv
    obtain ⟨δ, hδ⟩ := hEll
    have hCompact := R.hasCompactCartan_of_isEllipticRegular hR hTop hδ
    constructor
    · intro hNotEll
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      have hZero : (∫ k : R.maximalCompact, φ k *
          (R.cartanFiberSum hR hh (b n) (iK k) : ℂ) ∂R.maximalCompactHaar) = 0 := by
        apply integral_eq_zero_of_ae
        refine ae_of_all _ fun k => ?_
        change φ k * (R.cartanFiberSum hR hh (b n)
          ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ : ℂ) = 0
        rw [R.cartanFiberSum_eq_zero_on_maximalCompact hR hCompact hγ hNotEll hh (b n)
          (fun s hs => hbReg n s (subset_tsupport _ hs)) k, Complex.ofReal_zero, mul_zero]
      simpa only [hZero, mul_zero] using
        (hPair R.maximalCompactHaar iK (fun k : R.maximalCompact => φ k) n).symm
    · intro k hk
      have hkReg : R.IsRegular (k : G) := hk.symm ▸ hγ
      have hhK : R.IsCompactCartan h := by
        change R.IsCompactCartan (R.fixedSubalgebra (γ : G))
        rw [← hk]
        exact R.isCompactCartan_fixedSubalgebra_of_isRegular_maximalCompact hR hCompact hkReg
      have htK : R.cartanSubgroupToMaximalCompact hhK t = k := Subtype.ext hk.symm
      let : CompactSpace H := isCompact_iff_compactSpace.mp
        (R.isCompact_cartanSubgroup_of_isEllipticCartan hInner hhK.isEllipticCartan)
      have hμH : ((μH univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (ENNReal.toReal_ne_zero.mpr ⟨measure_univ_ne_zero.mpr (NeZero.ne μH), measure_ne_top _ _⟩)
      have hj : (R.compactSplitJacobian k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
        (R.compactSplitJacobian_pos (show R.fixedSubalgebra (k : G) ≤ R.realKAlgebra from hk.symm ▸ hhK.2)))
      have hLim := R.tendsto_integral_maximalCompact_mul_cartanFiberSum hTop hR hhK μH ht hbCont
        hb₀ hbC hbReg hb1 hbShrinks hφ hφInv
      rw [htK] at hLim
      rw [← R.compactSplitJacobian_eq_det k]
      let J : ℝ := R.compactSplitJacobian k
      let M : ℂ := ((m.centralizer univ).toReal * J : ℝ)
      have h := (tendsto_const_nhds (x := M * a)).mul hLim
      have hCancel : M * a * (((μH univ).toReal : ℂ)⁻¹ * ((J : ℂ)⁻¹ * φ t)) = φ k := by
        change (((m.centralizer univ).toReal * J : ℝ) : ℂ) * (c.toReal : ℂ)⁻¹ *
          (((μH univ).toReal : ℂ)⁻¹ * ((J : ℂ)⁻¹ * φ t)) = φ k
        rw [hMass, ENNReal.toReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
          show φ t = φ k from congrArg φ hk.symm]
        field_simp [hc, hμH, show (J : ℂ) ≠ 0 from hj]
      rw [hCancel] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      change (M * a) * _ = M * ∫ k' : R.maximalCompact, φ k' * ϕ n k' ∂R.maximalCompactHaar
      rw [show (∫ k' : R.maximalCompact, φ k' * ϕ n k' ∂R.maximalCompactHaar) = _ from
        hPair R.maximalCompactHaar iK (fun k' : R.maximalCompact => φ k') n, mul_assoc]

end Langlands.RealReductive
