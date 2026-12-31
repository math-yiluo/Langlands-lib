import Langlands.Stabilization.Local.WeightedPadic.PacketKernelAdjunction
import Langlands.GroupScheme.Rational.SemistandardSpectralFiberFinitenessProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Convolution

/-! # Kernel adjunction by translation and quotient inversion -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {P : Projection X}

section
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem packet_continuous (hp : IsPacket X P)
    (h : SchwartzBruhat (rationalPoints X.G)) : Continuous (P.value h) := by
  obtain ⟨s, t, hs⟩ := hp
  obtain ⟨ψ, _, _, he⟩ := hs h
  let g := rationalSemistandardThetaSingle s.centerInclusion s.splitComponent
    s.quotientHaar s.compactData t ψ
  have hm := s.schwartzMembership semistandardSpectralFiberFiniteness s.maximal s.generic
    s.special s.compactData_compact s.packets_compact g
  let : Nonempty (HarishChandraSchwartz.CompactOpenSubgroup (rationalPoints X.G)) :=
    ⟨⟨s.compact, s.compact_isCompact⟩⟩
  rw [GlobalSynthesis.weightedSynthesis_eq_sum, Finset.sum_eq_single t] at hm
  · rw [he]
    have ht := rationalSemistandardThetaComponent_single s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData t ψ
    rw [show rationalSemistandardThetaComponent s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData t g = ψ from ht] at hm
    obtain ⟨B, hB⟩ := (mem_schwartzSubmodule_iff _ _).mp hm
    exact continuous_of_mem_levelSubmodule (H := B) hB
  · intro u _ hu
    rw [show rationalSemistandardThetaComponent s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData u g = 0 from
        rationalSemistandardThetaComponent_single_ne _ _ _ _ hu ψ, map_zero, smul_zero]
  · intro ht
    have hz : rationalSemistandardThetaComponent s.centerInclusion s.splitComponent
        s.quotientHaar s.compactData t g = 0 := by
      apply Subtype.ext
      exact not_not.mp (fun hne => ht (g.property.2.mem_toFinset.mpr hne))
    rw [hz, map_zero, smul_zero]
end

variable [CharZero F] (hX : AdmissibleCharacter X)
  (h f : SchwartzBruhat (rationalPoints X.G))

include hX in
private theorem kernel_mk (P : Projection X) (x y : rationalPoints X.G) :
    packetKernel X P h f (leftQuotientMap (fixedCenter X) x) y =
      star (P.value h y) * ((X.D.ω x : ℂ) * f ((rationalTwist X.α).conj x y)) := by
  rw [packetKernel, weightedOrbit, dite_eq_left (fixedCenter_le_ker X hX)]
  rfl

include hX in
private theorem inner_integrable (hp : IsPacket X P) (q : LeftQuotient (fixedCenter X)) :
    Integrable (packetKernel X P h f q) X.D.dg := by
  induction q using Quotient.inductionOn with
  | h x =>
    let e := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight (rationalPoints.mapEquiv X.α x))
    let b := fun y => star (P.value h y) * (X.D.ω x : ℂ)
    have hb : Continuous b := (packet_continuous hp h).star.mul continuous_const
    have he : packetKernel X P h f (leftQuotientMap (fixedCenter X) x) = b * (f.val ∘ e) := by
      funext y
      rw [kernel_mk hX, ← mul_assoc]
      rfl
    change Integrable (packetKernel X P h f (leftQuotientMap (fixedCenter X) x)) _
    rw [he]
    exact (hb.mul (f.continuous.comp e.continuous)).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_homeomorph e).mul_left

private def reversed (P : Projection X) (x : rationalPoints X.G) : ℂ :=
  ∫ y, star (f y) * ((X.D.ω x : ℂ) * P.value h ((rationalTwist X.α).conj x y)) ∂X.D.dg

open Langlands.AlgebraicGeometry.PointTopology in
omit [CharZero F] in
private theorem reversed_continuous (hp : IsPacket X P) : Continuous (reversed h f P) := by
  let B := fun (x y : rationalPoints X.G) =>
    star (f y) * ((X.D.ω x : ℂ) * P.value h ((rationalTwist X.α).conj x y))
  have hc : Continuous (fun z : rationalPoints X.G × rationalPoints X.G =>
      (rationalTwist X.α).conj z.1 z.2) :=
    (continuous_fst.inv.mul continuous_snd).mul
      ((continuous_rationalPointMap F X.α.hom.hom.hom).comp continuous_fst)
  have hB : Continuous B.uncurry := (f.continuous.comp continuous_snd).star.mul
    ((X.D.continuous.comp continuous_fst).mul ((packet_continuous hp h).comp hc))
  have he : reversed h f P = fun x => ∫ y in tsupport f.val, B x y ∂X.D.dg := by
    funext x
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp only [B, image_eq_zero_of_notMem_tsupport hy, star_zero, zero_mul]
  rw [he]
  exact continuous_parametric_integral_of_continuous hB f.hasCompactSupport

open Aubert.General Langlands.AlgebraicGeometry.PointTopology in
include hX in
private theorem inner_eq (P : Projection X) (x : rationalPoints X.G) :
    (∫ y, packetKernel X P h f (leftQuotientMap (fixedCenter X) x) y ∂X.D.dg) =
      star (reversed h f P x⁻¹) := by
  let := X.D.reductive.smooth
  let : NonarchimedeanGroup (rationalPoints X.G) := Plancherel.rationalPoints_nonarchimedeanGroup X.G
  have : X.D.dg.IsMulRightInvariant :=
    HarishChandraSchwartz.isMulRightInvariant_of_modularCharacter_eq_one _
      (RationalPointFamily.rationalReductiveUnimodularity F X.G X.D.reductive standardCocharacter)
  let B := fun y => star (f y) *
    ((X.D.ω x⁻¹ : ℂ) * P.value h ((rationalTwist X.α).conj x⁻¹ y))
  have he : (∫ y, B ((rationalTwist X.α).conj x y) ∂X.D.dg) = ∫ y, B y ∂X.D.dg := by
    change (∫ y, B (x⁻¹ * y * rationalPoints.mapEquiv X.α x) ∂X.D.dg) = _
    rw [integral_mul_left_eq_self (fun z => B (z * rationalPoints.mapEquiv X.α x)) x⁻¹,
      integral_mul_right_eq_self]
  have hω : star (X.D.ω x⁻¹ : ℂ) = (X.D.ω x : ℂ) := by
    rw [map_inv, Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hX.1 x)]
    exact star_star _
  change _ = conj (∫ y, B y ∂X.D.dg)
  rw [← he, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  rw [kernel_mk hX]
  have hcancel : (rationalTwist X.α).conj x⁻¹ ((rationalTwist X.α).conj x y) = y := by
    rw [← TwistedSpace.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one,
      TwistedSpace.one_left, TwistedSpace.right_one]
  change _ = star (B _)
  simp only [B, hcancel, star_mul, star_star, hω]
  ring

/-- Adjunction of the two test slots, including the cutoff and the quotient measure. -/
theorem packetKernelAdjunction : PacketKernelAdjunction := by
  intro F _ _ _ _ _ X hX P hp h f
  refine ⟨inner_integrable hX h f hp, ?_⟩
  intro S le m
  let : MeasurableSpace (rationalPoints X.G ⧸ S) := borel _
  let : BorelSpace (rationalPoints X.G ⧸ S) := ⟨rfl⟩
  let e := Induction.quotientInversion S
  let K := fun q => ∫ y, packetKernel X P h f (leftQuotientProjection le q) y ∂X.D.dg
  let H := fun t => star (K (e.symm t))
  have hm (x : rationalPoints X.G) : H (QuotientGroup.mk x) = reversed h f P x := by
    change star (∫ y, packetKernel X P h f (leftQuotientMap (fixedCenter X) x⁻¹) y ∂X.D.dg) = _
    rw [inner_eq hX, inv_inv, star_star]
  have hc : Continuous H := by
    apply QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
    rw [show H ∘ QuotientGroup.mk = reversed h f P from funext hm]
    exact reversed_continuous h f hp
  have he (q) : K q = star (H (e q)) := by simp only [H, Homeomorph.symm_apply_apply, star_star]
  refine ⟨H, hc, hm, he, fun κ => ⟨?_, ?_⟩⟩
  · intro hκ hκc
    have hK : Continuous K := by
      rw [funext he]
      exact (hc.comp e.continuous).star
    let : m.ν.Regular := m.compat.regular
    exact (hκ.mul hK).integrable_of_hasCompactSupport hκc.mul_right
  · let A := fun t => star (κ (e.symm t)) * H t
    change (∫ q, κ q * K q ∂m.ν) = conj (∫ t, A t ∂m.ν.map e)
    have ha : (∫ t, A t ∂m.ν.map e) = ∫ q, A (e q) ∂m.ν :=
      integral_map_equiv e.toMeasurableEquiv A
    rw [ha, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with q
    change κ q * K q = star (A (e q))
    rw [he]
    simp only [A, Homeomorph.symm_apply_apply, star_mul, star_star, mul_comm]

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
