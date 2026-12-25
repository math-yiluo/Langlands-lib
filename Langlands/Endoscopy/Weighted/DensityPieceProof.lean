import Langlands.Endoscopy.Weighted.DensityPiece
import Langlands.Endoscopy.Weighted.RadicalTermsProof
import Mathlib.Tactic.Group

/-! # Moving orbits with a unipotent density: proof -/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily ChamberWeight RadicalNormalization

universe t m e u v

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RadicalOrbit

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}

/-- At a compatible point and a parameter with `det (1 - T b) ≠ 0`, the radical
change is a Haar measure rescaling. The unipotent part commutes with the
semisimple action and leaves `det (1 - T b)` unchanged. -/
theorem map_radicalChange_of_compatible [CharZero F] (R : RadicalOrbit F S)
    (ξ : RationalPoint.levi R.χ) (du : Measure (RationalPoint.unipotent R.χ)) [du.IsHaarMeasure]
    (b : Torus F I) (hT : LinearMap.det (1 - (R.T b).toLinearMap) ≠ 0) (hξ : R.Compatible ξ) :
    du.map (radicalChange R.χ (R.a b * ξ)) =
      ENNReal.ofReal ((LocalField.residueNormalizedAbsoluteValue F
        (LinearMap.det (1 - (R.T b).toLinearMap)))⁻¹) • du := by
  have : FiniteDimensional F (radicalSpace R.χ) := Module.Finite.of_basis R.basis
  obtain ⟨hc, U, hU, hu⟩ := hξ
  have hcomm : Commute U (R.T b).toLinearMap := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change (U (R.T b v) : RationalLie.Space R.G) = (R.T b (U v) : RationalLie.Space R.G)
    rw [hu, R.inverse, R.inverse, hu, smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev]
    have he : (R.a b : rationalPoints R.G) * ξ = ξ * R.a b := congrArg Subtype.val (hc b).eq
    rw [he]
  have hdet := det_one_sub_mul _ _ hcomm hU hT
  rw [← hdet]
  refine (radicalChangeStatement F R.G R.χ (R.a b * ξ) _ ?_ (hdet.trans_ne hT) du).2
  intro v
  simp only [LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply, Submodule.coe_sub,
    LinearEquiv.coe_coe, hu, R.inverse, smul_smul, Subgroup.coe_mul, mul_inv_rev]

/-- Conjugating `z` by a radical element `n` is right multiplication of `z` by
the changed radical variable. -/
theorem conj_eq_mul_radicalChange (R : RadicalOrbit F S) (z : RationalPoint.levi R.χ)
    (n : RationalPoint.unipotent R.χ) :
    (n : rationalPoints R.G)⁻¹ * z * n = (z : rationalPoints R.G) * radicalChange R.χ z n := by
  change (n : rationalPoints R.G)⁻¹ * z * n = (z : rationalPoints R.G) *
    ((((z : rationalPoints R.G)⁻¹) * n * ((z : rationalPoints R.G)⁻¹)⁻¹)⁻¹ * n)
  group

end RadicalOrbit

/-- On the support of the pulled back test the original unipotent variable lies
in the support set and agrees with the first Haar coordinate. -/
theorem densityActive : DensityActiveStatement.{t,m} := by
  intro I _ F _ _ _ _ _ S R A Q D
  filter_upwards [A.support, self_mem_nhdsWithin,
    (radicalRoots F I S R).filter_mono nhdsWithin_le_nhds] with b hs hb hroot
  intro y
  have hT := hroot.2 hb
  filter_upwards [Q.joint.1.quasiMeasurePreserving.ae (hs y), Q.agree, Q.compatible]
    with p hsp hagree hcomp
  have hmap := R.map_radicalChange_of_compatible (A.ξ p.1) A.du b hT hcomp
  have hc : AEMeasurable (radicalChange R.χ (R.a b * A.ξ p.1)) A.du :=
    (measurable_radicalChange R.χ _).aemeasurable
  have h1 : ∀ᵐ n' : RationalPoint.unipotent R.χ
      ∂(A.du.map (radicalChange R.χ (R.a b * A.ξ p.1))),
      let v := A.test b y p.1
        ((R.a b * A.ξ p.1 : RationalPoint.levi R.χ) * (n' : rationalPoints R.G))
      (p.1 ∉ A.T → v = 0) ∧ (p.1 ∈ A.T → ∀ z ∈ A.K,
        v = A.W.indicator (fun a => A.κ p.1 * A.u b y a) (A.e ((p.1, z), n'))) := by
    rw [hmap]
    exact Measure.ae_smul_measure hsp _
  filter_upwards [(Measure.tendsto_ae_map hc).eventually h1] with n hn hne
  have hx : p.1 ∈ A.T := by
    by_contra hx
    apply hne
    change A.test b y p.1 ((n : rationalPoints R.G)⁻¹ *
      (R.a b * A.ξ p.1 : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) = 0
    rw [R.conj_eq_mul_radicalChange]
    exact hn.1 hx
  exact ⟨hx, hagree.2 hx⟩

/-- The presentation, the heights and the extremal data give a piece in the
joint chart of the density. -/
theorem densityPresentation : DensityPresentationStatement.{t,m,e,u,v} := by
  intro I _ F _ _ _ _ _ S R M _ _ X B H P σ A U D Q E _ _ _ Φ a hΦ ha L V w hH hD hB
  obtain ⟨h, hneg, hG, hnorm, hev⟩ := hH
  have hact := densityActive.{t,m} Q D
  have hq := Q.joint.1.quasiMeasurePreserving
  refine ⟨R, D, Q.chart D, E, inferInstance, inferInstance, inferInstance, Φ, a, L, V, w, U.j,
    fun p => U.r p.1, U.k, U.c, A.nonempty, hΦ, ha, ?_, hD, hB, ?_, ?_, ?_⟩
  · -- the vector formula at the second projection, and the height witness `h n`
    filter_upwards [hev, hact] with b hb hb'
    refine Eventually.of_forall fun y => ?_
    filter_upwards [hq.ae hb.1, hb' y] with p hp hp'
    filter_upwards [hp, hp'] with n hn hn' hne
    obtain ⟨hx, heq⟩ := hn' hne
    refine ⟨fun ω => ?_, h n, hneg n, fun l => hG n b p l, fun C hC j => hnorm n C hC j⟩
    have hv := hn.1 hx p.2.2 ω
    have hp2 : p.2 = (p.1, p.2.2) := Prod.ext heq.symm rfl
    change w ω b (A.e (p.2, radicalChange R.χ (R.a b * A.ξ p.1) n)) = _
    rw [hp2]
    exact hv
  · -- the corrected weight
    filter_upwards [hev] with b hb
    refine Eventually.of_forall fun y => ?_
    filter_upwards [hq.ae hb.1] with p hp
    filter_upwards [hp] with n hn _
    exact ⟨h n, hneg n, fun l => hG n b p l, hn.2.1.trans (hb.2 n)⟩
  · -- the quotient measure, through the first marginal
    have h1 : MeasurePreserving
        (Prod.map (id : A.Y → A.Y)
          (Prod.map (Prod.fst : A.X × (A.X × A.Z) → A.X) (id : RationalPoint.unipotent R.χ → _)))
        (A.dy.prod (Q.π.prod A.du)) (A.dy.prod (A.ν.prod A.du)) :=
      (MeasurePreserving.id A.dy).prod (Q.joint.1.prod (MeasurePreserving.id A.du))
    exact U.measure.comp h1
  · -- the scalar and the test in the original variables
    filter_upwards [U.conjugate, hev] with b hb hb'
    obtain ⟨hδ, hx⟩ := hb
    refine ⟨hδ, Eventually.of_forall fun y => ?_⟩
    filter_upwards [hq.ae hx, hq.ae hb'.1] with p hp hp'
    filter_upwards [hp'] with n hn
    obtain ⟨hconj, htest⟩ := hp
    dsimp only
    refine ⟨?_, fun _ => hn.2.2 y⟩
    have hω : P.ω (U.r p.1 * U.j n.val * U.k y) = P.ω (U.r p.1 * U.k y) := by
      simp only [map_mul, U.trivial, mul_one]
    change A.test b y p.1 ((n : rationalPoints R.G)⁻¹ *
      (R.a b * A.ξ p.1 : RationalPoint.levi R.χ) * (n : rationalPoints R.G)) = _
    rw [htest y, U.intertwine, ← hconj, hω, B.conj_mul, B.conj_mul]

/-- Both parts of `DensityPieceStatement`. -/
theorem densityPiece : DensityPieceStatement.{t,m,e,u,v} :=
  ⟨densityActive, densityPresentation⟩

end Langlands.Endoscopy.Weighted.Unramified
