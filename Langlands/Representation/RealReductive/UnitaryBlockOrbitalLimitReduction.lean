import Langlands.Representation.RealReductive.UnitaryCollisionMultiplierLimit
import Langlands.Representation.RealReductive.UnitaryCollisionWeylFactors
import Langlands.Representation.RealReductive.UnitaryDefiniteCollisionLimit

/-!
# Reduction of the group orbital derivative limit to block Lie-algebra limits

The reference centralizer is a product of the unitary eigenvalue blocks.
Exponential descent and smooth multiplier cancellation transfer its
Lie-algebra identity limit to the group formula. The trace-normalized mass
in the block limit is the compact-form centralizer mass.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open Langlands.Shimura Langlands.TraceFormula
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator Topology

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "U" a:max p:max => AlgebraInvolution.unitary (unitaryProductBlockAdjoint a p)

/-- The sign exponent for the compact Cartan of the eigenvalue blocks. -/
def unitaryBlockNoncompactRootCount (a : ι → Fin n → ℂ) (p : ι → ℕ) : ℕ :=
  ∑ i : ι, ∑ b : UnitaryCluster (a i), unitaryClusterSignature (a i) (p i) b *
    (unitaryClusterSize (a i) b - unitaryClusterSignature (a i) (p i) b)

/-- The ratio of the real and complex Weyl group orders of the blocks. -/
def unitaryBlockWeylRatio (a : ι → Fin n → ℂ) (p : ι → ℕ) : ℝ :=
  ∏ i : ι, ∏ b : UnitaryCluster (a i),
    (((unitaryClusterSignature (a i) (p i) b).factorial : ℝ) *
      (unitaryClusterSize (a i) b - unitaryClusterSignature (a i) (p i) b).factorial) /
        (unitaryClusterSize (a i) b).factorial

/-- The block Lie-algebra input for the group limit. The group integrals
here are multiplied by the linear Vandermonde and integrated against the
ambient block Haar measure. The compact measure supplies the total mass in
the identity limit, before division by the regular torus mass. -/
def HasUnitaryBlockLieOrbitalIdentityLimit (a : ι → Fin n → ℂ) (p : ι → ℕ)
    (η : Measure (U a p)) (ν : Measure (U a (definiteSignature ι n))) : Prop :=
  ∀ F : UnitaryProductBlockMatrices a → ℂ, ContDiff ℝ ∞ F → HasCompactSupport F →
    let Φ (x : UnitaryBlockAngles a) :=
      unitaryBlockLinearVandermonde a x * unitaryBlockLieOrbitalIntegral a η F x
    let L := 𝓝[{x | unitaryBlockLinearVandermonde a x ≠ 0}] (0 : UnitaryBlockAngles a)
    (∀ j < Fintype.card (UnitaryBlockPositiveRoots a),
      IsBoundedUnder (· ≤ ·) L (fun x => ‖iteratedFDeriv ℝ j Φ x‖)) ∧
    Tendsto (unitaryBlockCollisionDerivative a Φ) L
      (𝓝 ((-1 : ℂ) ^ unitaryBlockNoncompactRootCount a p * (unitaryBlockWeylRatio a p : ℂ) *
        unitaryBlockCollisionDerivative a (unitaryBlockLinearVandermonde a) 0 *
        (ν univ).toReal * F 0))

omit [DecidableEq ι] in
private theorem bounded_iteratedFDeriv_comp_blockAngleEquiv {a : ι → Fin n → ℂ}
    {L : Filter Angles} {J : Filter (UnitaryBlockAngles a)} {j : ℕ}
    {F : UnitaryBlockAngles a → ℂ} (ht : Tendsto (unitaryBlockAngleEquiv a) L J)
    (hb : IsBoundedUnder (· ≤ ·) J (fun x => ‖iteratedFDeriv ℝ j F x‖)) :
    IsBoundedUnder (· ≤ ·) L (fun θ =>
      ‖iteratedFDeriv ℝ j (F ∘ unitaryBlockAngleEquiv a) θ‖) := by
  let e := unitaryBlockAngleEquiv a
  obtain ⟨B, hB⟩ := hb
  have hb' : ∀ᶠ θ in L, ‖iteratedFDeriv ℝ j F (e θ)‖ ≤ B :=
    ht.eventually (eventually_map.mp hB)
  refine ⟨B * ‖e.toContinuousLinearMap‖ ^ j, eventually_map.mpr ?_⟩
  filter_upwards [hb'] with θ hθ
  have hchain := e.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ
    (x := θ) (mem_univ _) j
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hchain
  change ‖iteratedFDeriv ℝ j (F ∘ e) θ‖ ≤ _
  rw [hchain]
  have hnorm := (iteratedFDeriv ℝ j F (e θ)).norm_compContinuousLinearMap_le
    (fun _ => e.toContinuousLinearMap)
  exact (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hnorm :
    ‖(iteratedFDeriv ℝ j F (e θ)).compContinuousLinearMap (fun _ => e)‖ ≤
      ‖iteratedFDeriv ℝ j F (e θ)‖ * ‖e.toContinuousLinearMap‖ ^ j).trans
    (mul_le_mul_of_nonneg_right hθ (by positivity))

/-- The block identity limits with lower derivative bounds imply the
orbital derivative limit at every torus reference point. -/
theorem unitaryOrbitalDerivativeLimit_of_blockLieOrbitalIdentityLimit
    (hLie : ∀ (a : ι → Fin n → ℂ) (c : ℝ), 0 < c →
      ∀ (η : Measure (U a p)) (ν : Measure (U a (definiteSignature ι n))),
        η.IsHaarMeasure → ν.IsHaarMeasure →
        HasUnitaryProductBlockTraceDensity a p η c →
        HasUnitaryProductBlockTraceDensity a (definiteSignature ι n) ν c →
        HasUnitaryBlockLieOrbitalIdentityLimit a p η ν) :
    UnitaryOrbitalDerivativeLimitStatement ι n p := by
  intro μ hμ c hc f hf θ₀ Mz N
  let : μ.IsHaarMeasure := hμ
  let z := torusPoint ι n p θ₀
  let d (i : ι) (k : Fin n) := circlePoint (θ₀ (i, k))
  let Φ := unitaryNormalizedOrbital μ c f
  have hΦ := contDiffOn_unitaryNormalizedOrbital (μ := μ) (c := c) hf
  refine ⟨Φ, fun θ hθ M => unitaryNormalizedOrbital_eq hc hf hθ M, hΦ,
    collisionDerivative_vandermonde_ne_zero θ₀, ?_⟩
  obtain ⟨η, hη, hηd, F, hF, hK, hF₀, hnear⟩ := exists_unitaryBlockLieOrbitalDescent Mz hf
  let p₀ := definiteSignature ι n
  let z₀ := torusPoint ι n p₀ θ₀
  have hdiag₀ (i : ι) : unitaryMatrices ι n p₀ z₀ i = Matrix.diagonal (d i) := rfl
  let e₀ := unitaryProductBlockCentralizerEquiv hdiag₀
  let ν := N.centralizer.map e₀.symm
  let : N.centralizer.IsHaarMeasure := N.haar
  have hν : ν.IsHaarMeasure := e₀.symm.isHaarMeasure_map N.centralizer
  have hνd : HasUnitaryProductBlockTraceDensity d p₀ ν c :=
    (hasTraceDensity_iff_unitaryProductBlockTraceDensity hdiag₀ N.centralizer c).mp N.density
  have hνmass : ν univ = N.centralizer univ := by
    have he₀ : Measurable (⇑e₀.symm) := e₀.symm.continuous.measurable
    change (N.centralizer.map e₀.symm) univ = _
    rw [Measure.map_apply he₀ MeasurableSet.univ, preimage_univ]
  obtain ⟨hbound, hbloc⟩ := hLie d c hc η ν hη hν hηd hνd F hF hK
  let e := unitaryBlockAngleEquiv d
  let Ψ (x : UnitaryBlockAngles d) :=
    unitaryBlockLinearVandermonde d x * unitaryBlockLieOrbitalIntegral d η F x
  let ψ := Ψ ∘ e
  let R : Set Angles := {x | vandermonde ι n (θ₀ + x) ≠ 0}
  let L : Filter Angles := 𝓝[R] 0
  let J := 𝓝[{x | unitaryBlockLinearVandermonde d x ≠ 0}] (0 : UnitaryBlockAngles d)
  let ρ : ℂ := ↑(c * (2 * Real.pi) ^ (Fintype.card ι * n))
  let C := unitaryCollisionExponentialConstant θ₀
  let A := unitaryCollisionExponentialMultiplier θ₀
  let B (x : Angles) := (C / ρ) * A x
  let D := collisionDerivative ι n θ₀
  have hL : L ≤ 𝓝 0 := nhdsWithin_le_nhds
  have hR : IsOpen R := isOpen_unitaryRegularAngles.preimage (continuous_const.add continuous_id)
  have hρ : ρ ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hc (pow_pos Real.two_pi_pos _)).ne'
  have hB : ContDiff ℝ ∞ B :=
    contDiff_const.mul (contDiff_unitaryCollisionExponentialMultiplier θ₀)
  have hB₀ : B 0 = C / ρ := by simp [B, A]
  have hBn : B 0 ≠ 0 := by
    rw [hB₀]
    exact div_ne_zero (unitaryCollisionExponentialConstant_ne_zero θ₀) hρ
  have hBw (w : UnitaryWeylGroup ι n)
      (hw : ∀ i k, d i (w i k) = d i k) (x : Angles) :
      B (permuteUnitaryAngles w x) = B x := by
    simp only [B, A, unitaryCollisionExponentialMultiplier_permute w hw]
  have ht : Tendsto e L J := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [map_zero] using e.continuous.continuousAt.tendsto.mono_left hL
    · have hregular := eventually_vandermonde_add_ne_zero_iff_unitaryCollisionLinearVandermonde_ne_zero θ₀
      filter_upwards [hregular.filter_mono hL, (self_mem_nhdsWithin : R ∈ L)] with x heq hx
      rw [unitaryBlockLinearVandermonde_eq_unitaryCollisionLinearVandermonde]
      exact heq.mp hx
  have hgerm : ∀ᶠ x in 𝓝 (0 : Angles), x ∈ R → Φ (θ₀ + x) = B x * ψ x := by
    filter_upwards [hnear] with x hx hxR
    have hI : torusOrbitGroupIntegral μ f (θ₀ + x) = unitaryBlockLieOrbitalIntegral d η F (e x) :=
      (hx hxR).symm
    change vandermonde ι n (θ₀ + x) * (torusOrbitGroupIntegral μ f (θ₀ + x) / ρ) =
      (C / ρ * A x) * (unitaryBlockLinearVandermonde d (e x) *
        unitaryBlockLieOrbitalIntegral d η F (e x))
    rw [hI, unitaryBlockLinearVandermonde_eq_unitaryCollisionLinearVandermonde,
      vandermonde_add_eq_unitaryCollisionExponential]
    dsimp [A, C]
    ring
  have hlocal : ∀ᶠ x in L, (fun y => Φ (θ₀ + y)) =ᶠ[𝓝 x] (fun y => B y * ψ y) := by
    filter_upwards [hgerm.eventually_nhds.filter_mono hL, (self_mem_nhdsWithin : R ∈ L)]
      with x hx hxR
    filter_upwards [hx, hR.mem_nhds hxR] with y hy hyR
    exact hy hyR
  have hψ : ∀ᶠ x in L, ContDiffAt ℝ ∞ ψ x := by
    filter_upwards [hlocal, (hB.continuous.continuousAt.eventually_ne hBn).filter_mono hL,
      (self_mem_nhdsWithin : R ∈ L)] with x hx hxB hxR
    have h₁ : ContDiffAt ℝ ∞ Φ (θ₀ + x) :=
      (hΦ _ hxR).contDiffAt (isOpen_unitaryRegularAngles.mem_nhds hxR)
    have h₂ : ContDiffAt ℝ ∞ (fun y => Φ (θ₀ + y)) x :=
      h₁.comp x (contDiffAt_const.add contDiffAt_id)
    refine (h₂.mul (hB.contDiffAt.inv hxB)).congr_of_eventuallyEq ?_
    filter_upwards [hx, hB.continuous.continuousAt.eventually_ne hxB] with y hy hyB
    change ψ y = Φ (θ₀ + y) * (B y)⁻¹
    rw [hy, mul_comm (B y), mul_assoc, mul_inv_cancel₀ hyB, mul_one]
  have hψbound : ∀ j < (collisionRoots ι n θ₀).card,
      IsBoundedUnder (· ≤ ·) L (fun x => ‖iteratedFDeriv ℝ j ψ x‖) := by
    intro j hj
    have hj' : j < Fintype.card (UnitaryBlockPositiveRoots d) := by
      rw [Fintype.card_congr (unitaryCollisionBlockRootEquiv θ₀), Fintype.card_coe]
      exact hj
    apply bounded_iteratedFDeriv_comp_blockAngleEquiv ht
    exact hbound j hj'
  have hDψ : D ψ =ᶠ[L] (unitaryBlockCollisionDerivative d Ψ ∘ e) := by
    filter_upwards [hψ] with x hx
    have hΨ : ContDiffAt ℝ ∞ Ψ (e x) := by
      have hx' : ContDiffAt ℝ ∞ ψ (e.symm (e x)) := by simpa only [e.symm_apply_apply] using hx
      have hcomp := hx'.comp (e x) e.symm.contDiff.contDiffAt
      have he : (e : Angles → UnitaryBlockAngles d) ∘ e.symm = id :=
        funext e.apply_symm_apply
      simpa only [ψ, Function.comp_assoc, he, comp_id] using hcomp
    exact collisionDerivative_comp_unitaryBlockAngleEquiv θ₀ hΨ
  have hlim := tendsto_collisionDerivative_mul_spectrumInvariant hL hB hBw hψ hψbound
    (hbloc.comp ht |>.congr' hDψ.symm)
  have hD : D (fun y => B y * ψ y) =ᶠ[L] (fun x => D Φ (θ₀ + x)) := by
    filter_upwards [hlocal] with x hx
    have h := (hx.iteratedFDeriv ℝ (collisionRoots ι n θ₀).card).eq_of_nhds
    rw [iteratedFDeriv_comp_add_left] at h
    exact congrArg (fun T => T (fun j =>
      rootDirection ι n ((collisionRoots ι n θ₀).equivFin.symm j))) h.symm
  have hshift : Tendsto (fun θ : Angles => θ - θ₀) (𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀) L := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun θ : Angles => θ - θ₀) := continuous_id.sub continuous_const
      simpa only [sub_self] using hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[{θ | vandermonde ι n θ ≠ 0}] θ₀ ≤ 𝓝 θ₀)
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      change vandermonde ι n (θ₀ + (θ - θ₀)) ≠ 0
      simpa only [show θ₀ + (θ - θ₀) = θ by abel] using hθ
  have hDref : collisionDerivative ι n θ₀ (vandermonde ι n) θ₀ =
      C * unitaryBlockCollisionDerivative d (unitaryBlockLinearVandermonde d) 0 := by
    have hP : (unitaryBlockLinearVandermonde d ∘ e) = unitaryCollisionLinearVandermonde θ₀ :=
      funext (unitaryBlockLinearVandermonde_eq_unitaryCollisionLinearVandermonde θ₀)
    have hP' : unitaryBlockLinearVandermonde d = unitaryCollisionLinearVandermonde θ₀ ∘ e.symm := by
      funext y
      simpa only [comp_apply, e.apply_symm_apply] using congrFun hP (e.symm y)
    have hPc : ContDiff ℝ ∞ (unitaryBlockLinearVandermonde d) := by
      rw [hP']
      exact (contDiff_unitaryCollisionLinearVandermonde θ₀).comp e.symm.contDiff
    have hroot := collisionDerivative_comp_unitaryBlockAngleEquiv θ₀ (x := 0)
      (F := unitaryBlockLinearVandermonde d) hPc.contDiffAt
    rw [map_zero] at hroot
    rw [collisionDerivative_vandermonde_eq_unitaryCollisionLinearVandermonde, ← hP]
    exact congrArg (C * ·) hroot
  have htarget := (hlim.congr' hD).comp hshift
  have hmass := CompactFormMeasures.toReal_torus_univ N
  rw [hB₀, hF₀, hνmass] at htarget
  convert htarget using 1
  · funext θ
    change D Φ θ = D Φ (θ₀ + (θ - θ₀))
    rw [show θ₀ + (θ - θ₀) = θ by abel]
  · congr 1
    rw [hDref, noncompactCollisionCount_eq_sum_unitaryClusterSignature,
      weylRatio_eq_prod_unitaryClusterWeylRatios, CompactFormMeasures.volume, hmass]
    simp only [unitaryBlockNoncompactRootCount, unitaryBlockWeylRatio, ρ, Complex.ofReal_div]
    ring

end

end Langlands.RealReductive
