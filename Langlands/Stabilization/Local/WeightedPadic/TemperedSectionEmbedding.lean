import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Representation.Exponents.ArbitraryParabolicLeviPoints
import Langlands.Representation.Exponents.LeviRadicalCompactSubgroups

/-! # The ordinary representation on sections at an imaginary parameter -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TemperedInduction
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted
open Langlands.AlgebraicGeometry.PointTopology Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X M) (e : HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "α₀" => rationalPoints.mapEquiv X.α

theorem openBasis (X : SourceSpace F) : NonarchimedeanGroup (rationalPoints X.G) where
  is_nonarchimedean U hU := by
    obtain ⟨K, _, hK⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints X.G)).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

/-- Moving the unipotent coordinate through the twisting origin. -/
theorem originU (a : L.L.chart.U) :
    L.L.z * α₀ a.val = (L.L.chart.adU 1 a).val * L.L.z := by
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j 1) a.val
  rw [← L.L.chart.restrict, L.L.origin, map_one, one_mul] at h
  exact h

/-- Ordinary conjugation on the radical is the quotient of two twisted actions. -/
def ordinaryAd (m : M₀) : L.L.chart.U ≃ₜ* L.L.chart.U :=
  (L.L.chart.adU 1).symm.trans (L.L.chart.adU m)

theorem ordinaryAd_mul (m : M₀) (a : L.L.chart.U) :
    (ordinaryAd L m a).val * L.L.chart.i m = L.L.chart.i m * a.val := by
  obtain ⟨b, rfl⟩ := (L.L.chart.adU 1).surjective a
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j m) b.val
  rw [← L.L.chart.restrict, L.L.origin] at h
  change L.L.chart.i m * L.L.z * α₀ b.val = (L.L.chart.adU m b).val * (L.L.chart.i m * L.L.z) at h
  rw [mul_assoc, originU, ← mul_assoc, ← mul_assoc] at h
  change (L.L.chart.adU m ((L.L.chart.adU 1).symm _)).val * _ = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (mul_right_cancel h).symm

theorem char_adU [LocallyCompactSpace L.L.chart.U] (m : M₀) :
    mulEquivHaarChar (L.L.chart.adU m) = L.L.chart.root m ^ 2 := by
  let : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  apply ParabolicChart.scale_unique L.L.chart.du
  rw [ENNReal.coe_pow, ← L.L.chart.modulus]
  let c := mulEquivHaarChar (L.L.chart.adU m)
  have h : (c : ℝ≥0∞) • L.L.chart.du.map (L.L.chart.adU m) = L.L.chart.du :=
    mulEquivHaarChar_smul_map _ _
  conv_lhs => rw [← h, smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne') ENNReal.coe_ne_top, one_smul]

theorem char_ordinaryAd [LocallyCompactSpace L.L.chart.U] (m : M₀) :
    mulEquivHaarChar (ordinaryAd L m) = (L.L.chart.root m / L.L.chart.root 1) ^ 2 := by
  rw [ordinaryAd, mulEquivHaarChar_trans, mulEquivHaarChar_symm, char_adU, char_adU,
    div_pow, div_eq_mul_inv, mul_comm]

private theorem char_borel {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [meas : MeasurableSpace H] [BorelSpace H] (φ : H ≃ₜ* H) :
    (letI : MeasurableSpace H := borel H
     letI : BorelSpace H := ⟨rfl⟩
     mulEquivHaarChar φ) = mulEquivHaarChar φ := by
  have h : meas = borel H := BorelSpace.measurable_eq
  subst meas
  rfl

theorem phase_zero (x : Λ) : phase x 0 = 1 := by
  change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = _
  simp only [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

private theorem half_eq (U : Subgroup G₀) (hu : L.L.chart.U = U)
    (hU : IsClosed (U : Set G₀)) (H : Subgroup G₀)
    (hH : H ≤ Subgroup.normalizer (U : Set G₀)) (b : H) (m : M₀)
    (hm : b.val = L.L.chart.i m) :
    (HaarModulus.closedHalfCharacter U hU H hH b : ℂ) = inducingFactor L e 0 m := by
  subst U
  let : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  let n : Subgroup.normalizer (L.L.chart.U : Set G₀) := ⟨b.val, hH b.property⟩
  have hn : HaarModulus.normalizerConj L.L.chart.U n = ordinaryAd L m := by
    ext a : 1
    apply Subtype.ext
    change b.val * a.val * b.val⁻¹ = (ordinaryAd L m a).val
    rw [hm, ← ordinaryAd_mul, mul_inv_cancel_right]
  rw [HaarModulus.closedHalfCharacter_eq, HaarModulus.halfCharacter_apply,
    HaarModulus.restrictCharacter_apply, HaarModulus.normalizerCharacter_apply, hn,
    char_borel, char_ordinaryAd, NNReal.sqrt_sq]
  simp [inducingFactor, phase_zero]

variable [NonarchimedeanGroup (rationalPoints X.G)]

local notation "D₀" => isSemidirectDecomposition_pointImage L.L.incl L.L.levi L.L.radical
    L.L.parabolic.isClosedSubgroup L.L.unipotent L.L.decomposition
local notation "C₀" => isClosed_pointImage_comp L.L.incl L.L.radical
    L.L.parabolic.isClosedSubgroup (IsUnipotentRadical.isClosedSubgroup (And.left L.L.unipotent))
local notation "E₀" => leviPointsEquiv L.L.incl L.L.levi L.L.parabolic L.L.rational
local notation "I₀" => leviInductionFunctor L.L.incl L.L.levi L.L.radical
    L.L.parabolic L.L.unipotent L.L.rational L.L.decomposition

variable (ν : RealTorus Λ) (σ : TemperedOmega.{u} M) (j : τ.π ≃ₗ[ℂ] σ.π)
  (hj : ∀ m v, j (phase (e ((twistedHeight M.α).height m)) ν • τ.π.representation m v) =
    σ.π.representation m (j v))

include hj in
private theorem covariance (f : sections L e τ ν) (q : pointImage L.L.incl) (x : G₀) :
    j (f.val (q.val * x)) =
      inducingRepresentation D₀ C₀ (SmoothRep.pullback (E₀).symm σ.π) q (j (f.val x)) := by
  let m := (E₀).symm ((D₀).projection q)
  have hm : ((D₀).projection q).val = L.L.chart.i m := by
    rw [L.L.points, ← leviPointsEquiv_apply_coe L.L.incl L.L.levi L.L.parabolic L.L.rational]
    exact congrArg Subtype.val ((E₀).apply_symm_apply _).symm
  have ha : ((D₀).projection q).val⁻¹ * q.val ∈ L.L.chart.U := by
    rw [L.L.range]
    exact (D₀).projection_inv_mul_mem q
  let a : L.L.chart.U := ⟨_, ha⟩
  have hq : L.L.chart.i m * a.val = q.val := by rw [← hm]; exact mul_inv_cancel_left _ _
  have h := f.property.2 m a x
  rw [hq] at h
  change _ = (HaarModulus.closedHalfCharacter _ C₀ _ (D₀).le_normalizer q : ℂ) •
    σ.π.representation m (j (f.val x))
  rw [closedHalfCharacter_eq_comp_projection D₀ C₀
    (isUnimodularModulus_pointImage_radical L.L.incl L.L.radical
      L.L.parabolic.isClosedSubgroup L.L.unipotent.1), MonoidHom.comp_apply,
    half_eq L e (pointImage (L.L.radical ≫ L.L.incl)) L.L.range (C₀) _ (D₀).levi_le_normalizer _ _ hm]
  have hfac : inducingFactor L e ν m = inducingFactor L e 0 m *
      phase (e ((twistedHeight M.α).height m)) ν := by simp [inducingFactor, phase_zero]
  rw [h, hfac, mul_smul, map_smul, hj]

variable {L e τ} {R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s}
  {P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)}

include hj in
/-- Embed the section action in ordinary normalized induction of a realization
of the height twist of the Levi representation. -/
theorem embedding (hP : Induces L e τ R P) :
    ∃ T : (P.ρ ν).IntertwiningMap ((I₀).obj σ.π).representation, Function.Injective T := by
  let T : (P.ρ ν).IntertwiningMap ((I₀).obj σ.π).representation :=
    { toFun := fun f => ⟨⟨fun x => j ((R ν f).val x), covariance L e τ ν σ j hj (R ν f)⟩, by
        obtain ⟨K, hK⟩ := (P.admissible ν).1 f
        refine ⟨K, fun k => Subtype.ext (funext fun x => ?_)⟩
        change j ((R ν f).val (x * k.val)) = j ((R ν f).val x)
        rw [← hP.1, show P.ρ ν k.val f = f from hK k]⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change j ((R ν (f + g)).val x) = j ((R ν f).val x) + j ((R ν g).val x)
        rw [map_add, ← map_add j]; rfl
      map_smul' := by
        intro c f
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change j ((R ν (c • f)).val x) = c • j ((R ν f).val x)
        rw [map_smul, ← map_smul j]; rfl
      isIntertwining' := fun g => LinearMap.ext fun f =>
        Subtype.ext (Subtype.ext (funext fun x => congrArg j (hP.1 ν g f x))) }
  refine ⟨T, fun f g h => (R ν).injective (Subtype.ext (funext fun x => j.injective ?_))⟩
  exact congrArg (fun w => w.val.val x) (show T f = T g from h)

end Langlands.Stabilization.Local.WeightedPadic.TemperedInduction
