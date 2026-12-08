import Langlands.Representation.RealReductive.UnitaryCartan.RegularMeasures
import Langlands.Representation.RealReductive.UnitaryCartan.WeylDerivatives
import Langlands.Representation.RealReductive.UnitaryCartan.WeylWeights

/-! # Reduction of the stable orbital limit to the ordinary limits -/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open Langlands.TraceFormula
open scoped ContDiff Topology

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

local notation "E" => TorusAngles ι n
local notation "W" => UnitaryWeylGroup ι n
local notation "V" => vandermonde ι n
local notation "regularAngles" => Set.ofPred (fun θ : E => V θ ≠ 0)
local notation "K" p:max =>
  (Nat.card (Subtype fun w : W => w ∈ signatureWeylSubgroup (n := n) p) : ℂ)

/-- Sum the Vandermonde-normalized Weyl translates with the inverse Weyl signs.
The signs bring the summands to a common Vandermonde. -/
def unitaryWeylAlternatingSum (Φ : W → E → ℂ) (θ : E) : ℂ :=
  ∑ w, (unitaryWeylSign w)⁻¹ * Φ w (permuteUnitaryAngles w θ)

variable (p : ι → ℕ)
local notation "G" => productUnitaryGroup ι n p

private theorem unitaryWeylAlternatingSum_eq_regular {μG : Measure G} [IsMulLeftInvariant μG]
    {c : ℝ} {f : G → ℂ} {Φ : W → E → ℂ}
    (hΦ : ∀ w θ, V θ ≠ 0 → ∀ M : OrbitMeasures ι n p μG (torusPoint ι n p θ) c,
      Φ w θ = V θ * orbitalIntegral (torusPoint ι n p θ) M.quotient f)
    {θ : E} (hθ : V θ ≠ 0) (M : StableClassMeasures ι n p μG (torusPoint ι n p θ) c) :
    unitaryWeylAlternatingSum Φ θ = K p * (V θ * M.stableOrbitalIntegral f) := by
  have hreg := (isRegularPoint_torusPoint_iff p θ).mpr hθ
  have hrep (j : Fin M.size) :
      ∃ w : W, IsConj (torusPoint ι n p (permuteUnitaryAngles w θ)) (M.representatives j) :=
    exists_isConj_permuteUnitaryAngles p ((M.stablyConjugate j).isRegularPoint hreg)
      (M.stablyConjugate j)
  have hcover (w : W) :
      ∃ j, IsConj (M.representatives j) (torusPoint ι n p (permuteUnitaryAngles w θ)) :=
    M.exhaustive _ (isStablyConjugate_permuteUnitaryAngles p w θ)
  unfold unitaryWeylAlternatingSum StableClassMeasures.stableOrbitalIntegral
  rw [Finset.mul_sum]
  refine sum_unitaryWeyl_weighted p θ M.representatives M.distinct hrep hcover _ _ ?_
  intro w j hj
  have hw : V (permuteUnitaryAngles w θ) ≠ 0 :=
    (vandermonde_ne_zero_permute_iff w θ).mpr hθ
  obtain ⟨O, hO⟩ := (M.orbit j).exists_conj hj
  rw [hΦ w _ hw O, hO, vandermonde_permuteUnitaryAngles, weylRatio_of_regular p hw,
    Complex.ofReal_one, one_mul, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (unitaryWeylSign_ne_zero w), one_mul]

variable {p}

private theorem collisionDerivative_unitaryWeylAlternatingSum (θ₀ : E) {θ : E}
    {Φ : W → E → ℂ} (hθ : θ ∈ regularAngles)
    (hΦ : ∀ w, ContDiffOn ℝ ∞ (Φ w) regularAngles) :
    collisionDerivative ι n θ₀ (unitaryWeylAlternatingSum Φ) θ =
      ∑ w, (unitaryWeylSign w)⁻¹ * (unitaryCollisionOrientation w θ₀ •
        collisionDerivative ι n (permuteUnitaryAngles w θ₀) (Φ w) (permuteUnitaryAngles w θ)) := by
  have hw (w : W) : permuteUnitaryAngles w θ ∈ regularAngles :=
    (vandermonde_ne_zero_permute_iff w θ).mpr hθ
  have hs : IsOpen regularAngles := isOpen_unitaryRegularAngles
  have hcomp (w : W) : ContDiffAt ℝ ∞ (Φ w ∘ permuteUnitaryAngles w) θ :=
    ((hΦ w).contDiffAt (hs.mem_nhds (hw w))).comp θ
      (permuteUnitaryAnglesLinear w).contDiff.contDiffAt
  have hsum : collisionDerivative ι n θ₀ (unitaryWeylAlternatingSum Φ) θ =
      ∑ w, collisionDerivative ι n θ₀
        (fun x => (unitaryWeylSign w)⁻¹ * (Φ w ∘ permuteUnitaryAngles w) x) θ := by
    let F (w : W) (x : E) := (unitaryWeylSign w)⁻¹ * (Φ w ∘ permuteUnitaryAngles w) x
    let v (j : Fin (collisionRoots ι n θ₀).card) :=
      rootDirection ι n ((collisionRoots ι n θ₀).equivFin.symm j)
    change iteratedFDeriv ℝ _ (fun x => ∑ w, F w x) θ v =
      ∑ w, iteratedFDeriv ℝ _ (F w) θ v
    have hF (w : W) : ContDiffAt ℝ ∞ (F w) θ := contDiffAt_const.mul (hcomp w)
    have h := iteratedFDeriv_fun_sum_apply (n := (collisionRoots ι n θ₀).card)
      (u := (Finset.univ : Finset W)) (fun w _ => (hF w).of_le (by simp))
    rw [h]
    simp only [_root_.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [collisionDerivative_const_mul θ₀ _ (hcomp w),
    collisionDerivative_comp_permuteUnitaryAngles w θ₀ hs (hΦ w) (hw w)]

private theorem tendsto_weylCollisionDerivative (w : W) (θ₀ : E) {Φ : E → ℂ} {a : ℂ}
    (h : Tendsto (collisionDerivative ι n (permuteUnitaryAngles w θ₀) Φ)
      (𝓝[regularAngles] (permuteUnitaryAngles w θ₀))
      (𝓝 (collisionDerivative ι n (permuteUnitaryAngles w θ₀) V (permuteUnitaryAngles w θ₀) * a))) :
    Tendsto (fun θ => (unitaryWeylSign w)⁻¹ * (unitaryCollisionOrientation w θ₀ •
        collisionDerivative ι n (permuteUnitaryAngles w θ₀) Φ (permuteUnitaryAngles w θ)))
      (𝓝[regularAngles] θ₀) (𝓝 (collisionDerivative ι n θ₀ V θ₀ * a)) := by
  have hp : Tendsto (permuteUnitaryAngles w) (𝓝[regularAngles] θ₀)
      (𝓝[regularAngles] (permuteUnitaryAngles w θ₀)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (permuteUnitaryAnglesLinear w).continuous.continuousAt.continuousWithinAt
    · exact eventually_nhdsWithin_of_forall (fun θ hθ =>
        (vandermonde_ne_zero_permute_iff w θ).mpr hθ)
  have ht := ((h.comp hp).const_smul (unitaryCollisionOrientation w θ₀)).const_mul
    (unitaryWeylSign w)⁻¹
  rw [← smul_mul_assoc, collisionDerivative_vandermonde_permute, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ (unitaryWeylSign_ne_zero w), one_mul] at ht
  exact ht

variable (p)

private theorem stableSmoothExtension_value {μG : Measure G} [IsHaarMeasure μG]
    {c : ℝ} (hc : 0 < c) {f : G → ℂ} (hf : IsTestFunction ι n p f)
    (hOrd : UnitaryOrbitalDerivativeLimitStatement ι n p)
    {F : E → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFreg : ∀ θ, V θ ≠ 0 →
      ∀ M : StableClassMeasures ι n p μG (torusPoint ι n p θ) c, F θ = M.stableOrbitalIntegral f)
    (hM : ∀ θ, V θ ≠ 0 → Nonempty (StableClassMeasures ι n p μG (torusPoint ι n p θ) c))
    (θ₀ : E) (Mz : TorusStableClassMeasures ι n p μG θ₀ c) (N : CompactFormMeasures ι n θ₀ c) :
    F θ₀ = (N.volume : ℂ) * Mz.signedStableOrbitalIntegral f := by
  classical
  let q (j : Fin Mz.size) := torusPoint ι n p (Mz.angles j)
  have hcover (w : W) : ∃ j, IsConj (q j) (torusPoint ι n p (permuteUnitaryAngles w θ₀)) :=
    Mz.exhaustive _ (isStablyConjugate_permuteUnitaryAngles p w θ₀)
  choose rep hrep using hcover
  choose Mw hMw using fun w => (Mz.orbit (rep w)).exists_conj (hrep w)
  choose Nw hNw using fun w => N.exists_permuteUnitaryAngles w
  choose Φ hΦ using fun w => hOrd μG c hc f hf (permuteUnitaryAngles w θ₀) (Mw w) (Nw w)
  let B := collisionDerivative ι n θ₀ V θ₀
  let a (j : Fin Mz.size) := (-1 : ℂ) ^ noncompactCollisionCount ι n p (Mz.angles j) *
    orbitalIntegral (q j) (Mz.orbit j).quotient f
  let r (w : W) := (weylRatio ι n p (permuteUnitaryAngles w θ₀) : ℂ)
  have hweights : (∑ w, r w * a (rep w)) = K p * Mz.signedStableOrbitalIntegral f := by
    refine sum_unitaryWeyl_weighted p θ₀ q Mz.distinct ?_ (fun w => ⟨rep w, hrep w⟩) _ a ?_
    · intro j
      obtain ⟨w, hw⟩ := (isStablyConjugate_torusPoint_iff p θ₀ (Mz.angles j)).mp
        (Mz.stablyConjugate j)
      refine ⟨w, ?_⟩
      rw [hw]
    · intro w j hj
      have he : rep w = j := by
        by_contra hne
        exact Mz.distinct hne ((hrep w).trans hj.symm)
      rw [he]
  have hlim_w (w : W) :
      Tendsto (fun θ => (unitaryWeylSign w)⁻¹ * (unitaryCollisionOrientation w θ₀ •
          collisionDerivative ι n (permuteUnitaryAngles w θ₀) (Φ w) (permuteUnitaryAngles w θ)))
        (𝓝[regularAngles] θ₀) (𝓝 ((B * (N.volume : ℂ)) * (r w * a (rep w)))) := by
    rw [mul_assoc]
    apply tendsto_weylCollisionDerivative
    have h := (hΦ w).2.2.2
    rw [← noncompactCollisionCount_eq_of_isConj p (hrep w), hNw w, hMw w f] at h
    convert h using 2
    unfold r a
    ring
  have hlBoundary : Tendsto (collisionDerivative ι n θ₀ (unitaryWeylAlternatingSum Φ))
      (𝓝[regularAngles] θ₀) (𝓝 ((B * (N.volume : ℂ)) * (K p * Mz.signedStableOrbitalIntegral f))) := by
    have h := tendsto_finsetSum Finset.univ fun w _ => hlim_w w
    rw [← Finset.mul_sum, hweights] at h
    exact tendsto_nhdsWithin_congr
      (fun θ hθ => (collisionDerivative_unitaryWeylAlternatingSum θ₀ hθ
        (fun w => (hΦ w).2.1)).symm) h
  let P (θ : E) := K p * (V θ * F θ)
  have hP : ContDiff ℝ ∞ P :=
    contDiff_const.mul (contDiff_unitaryVandermonde.mul hF)
  have hEq {θ : E} (hθ : θ ∈ regularAngles) : unitaryWeylAlternatingSum Φ θ = P θ := by
    obtain ⟨M⟩ := hM θ hθ
    rw [unitaryWeylAlternatingSum_eq_regular p (fun w => (hΦ w).1) hθ M]
    simp only [P, hFreg θ hθ M]
  have hcont : Continuous (collisionDerivative ι n θ₀ P) :=
    (continuous_eval_const _).comp
      (hP.continuous_iteratedFDeriv (m := (collisionRoots ι n θ₀).card) (by simp))
  have hlSmooth : Tendsto (collisionDerivative ι n θ₀ (unitaryWeylAlternatingSum Φ))
      (𝓝[regularAngles] θ₀) (𝓝 (K p * (B * F θ₀))) := by
    have h := hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := θ₀) (s := regularAngles))
    have hv : collisionDerivative ι n θ₀ P θ₀ = K p * (B * F θ₀) := by
      unfold P
      rw [collisionDerivative_const_mul θ₀ _ (contDiff_unitaryVandermonde.mul hF).contDiffAt,
        collisionDerivative_vandermonde_mul θ₀ hF.contDiffAt]
    rw [hv] at h
    refine tendsto_nhdsWithin_congr (fun θ hθ => ?_) h
    have he : unitaryWeylAlternatingSum Φ =ᶠ[𝓝 θ] P := by
      filter_upwards [isOpen_unitaryRegularAngles.mem_nhds hθ] with x hx
      exact hEq hx
    unfold collisionDerivative
    rw [(he.iteratedFDeriv ℝ (collisionRoots ι n θ₀).card).eq_of_nhds]
  let : (𝓝[regularAngles] θ₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_unitaryRegularAngles θ₀)
  have he := tendsto_nhds_unique hlSmooth hlBoundary
  have hK : K p ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := ↥(signatureWeylSubgroup (n := n) p))).ne'
  apply mul_left_cancel₀ (mul_ne_zero hK (collisionDerivative_vandermonde_ne_zero θ₀))
  calc
    _ = K p * (B * F θ₀) := mul_assoc _ _ _
    _ = _ := he
    _ = _ := by ring

/-- Shelstad's stable limit follows from the smooth extension and ordinary derivative
limit on the same unitary group. -/
theorem unitaryStableOrbitalLimit_of_smoothExtension_and_derivativeLimit
    (hSmooth : UnitaryStableSmoothExtensionStatement ι n p)
    (hOrd : UnitaryOrbitalDerivativeLimitStatement ι n p) :
    UnitaryStableOrbitalLimitStatement ι n p := by
  intro μG _ c hc f hf hvan θ₀ Mz N ε hε
  by_cases hex : ∃ θ : E, V θ ≠ 0 ∧ Nonempty (StableClassMeasures ι n p μG (torusPoint ι n p θ) c)
  · obtain ⟨θ', hθ', ⟨M'⟩⟩ := hex
    obtain ⟨O'⟩ := M'.nonempty_orbit
    have hM (θ : E) (hθ : V θ ≠ 0) :
        Nonempty (StableClassMeasures ι n p μG (torusPoint ι n p θ) c) :=
      StableClassMeasures.nonempty_of_regularOrbit (O'.atRegularTorusPoint hθ' hθ) hθ
    obtain ⟨F, hF, hFreg⟩ := hSmooth μG c hc f hf hvan
    have hv := stableSmoothExtension_value p hc hf hOrd hF hFreg hM θ₀ Mz N
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hF.continuous.continuousAt ε hε
    refine ⟨δ, hδ, fun θ hd hθ M => ?_⟩
    rw [← hFreg θ hθ M, ← hv, ← dist_eq_norm]
    exact hclose hd
  · exact ⟨1, zero_lt_one, fun θ _ hθ M => (hex ⟨θ, hθ, ⟨M⟩⟩).elim⟩

end Langlands.RealReductive
