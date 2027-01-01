import Langlands.Stabilization.Local.Archimedean.RhoLeviExpansion
import Langlands.Stabilization.Local.Archimedean.RhoFamilyProof
import Langlands.Stabilization.Local.Archimedean.RationalWeightedCharacterProof

/-! # The single Levi sum for rational weighted characters (MW IX.5.4)

Indexing the factors of (2) by the opposite roots puts the chamber product in the form
required by `LeviProductStatement`. Its limit pulls back to the off-wall approach defining
the ordinary weighted character in (3).
-/

noncomputable section

open Complex Filter Classical
open scoped RealInnerProductSpace Topology
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting
open Langlands.TraceFormula.Ordinary.WeightedCharacter
  (LeviProductStatement scalarChambers correct weight HasWeight IsFamilyGerm)

namespace Langlands.Stabilization.Local.Archimedean

universe u v w

private theorem analytic_gammaR {z : ℂ} (hz : Gammaℝ z ≠ 0) : AnalyticAt ℂ Gammaℝ z := by
  have h : AnalyticAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
    (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero hz)
  simpa only [inv_inv] using h

private theorem analytic_root (N : ℕ) {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    AnalyticAt ℂ (realRootRho N) z ∧ realRootRho N z ≠ 0 := by
  have hn := gammaZero_ne_zero hz
  obtain ⟨h0, h1⟩ := div_ne_zero_iff.mp hn
  have ha : AnalyticAt ℂ gammaZero z := (analytic_gammaR h0).div
    ((analytic_gammaR h1).comp_of_eq (f := fun s => s + 1) (by fun_prop) rfl) h1
  exact ⟨ha.zpow hn, zpow_ne_zero _ hn⟩

/-- At a nonintegral parameter the four-factor correction is complex analytic at the origin. -/
theorem analyticAt_rhoCorrection (N : ℕ) {x : ℂ} (hx : ∀ n : ℤ, x ≠ n) :
    AnalyticAt ℂ (rhoCorrection N x) 0 := by
  obtain ⟨hp, hpn⟩ := analytic_root N (z := x) (fun m h => hx (-m) (by simp [h]))
  obtain ⟨hm, hmn⟩ := analytic_root N (z := -x) (fun m h => hx m (by simp [neg_inj.mp h]))
  have ht : AnalyticAt ℂ (fun s : ℂ => s / 2) 0 := by fun_prop
  have h2 : AnalyticAt ℂ (fun s : ℂ => (realRootRho N (x + s / 2))⁻¹) 0 :=
    (hp.inv hpn).comp_of_eq (analyticAt_const.add ht) (by simp)
  have h3 : AnalyticAt ℂ (fun s : ℂ => (realRootRho N (-x - s / 2))⁻¹) 0 :=
    (hm.inv hmn).comp_of_eq (analyticAt_const.sub ht) (by simp)
  have h4 : AnalyticAt ℂ (fun s : ℂ => realRootRho N (x + s)) 0 :=
    hp.comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  exact ((analyticAt_const.mul h2).mul h3).mul h4

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {T : Finset E} {N : E → ℕ} {x : E → ℂ}

/-- For each parabolic, the negative roots in `T` contribute the shifts indexed by their
opposites. The parameter equality includes the coroot scale. -/
theorem rhoChambers_eq_scalarChambers (hR : IsRootSet R)
    (hT : ∀ β ∈ T, β ∈ R ∧ restrictedRoot a β ≠ 0) (N : E → ℕ) (x : E → ℂ)
    (S : Finset E) (hS : S ∈ parabolics R a) (Λ : StrongDual ℝ a) :
    rhoChambers a T N x S Λ = scalarChambers a (T.image Neg.neg) (rhoShift N x) S Λ := by
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hS
  rw [rhoChambers_eq_prod, scalarChambers, correct, mul_one,
    Finset.prod_image neg_injective.injOn]
  refine Finset.prod_congr rfl fun β hβ => ?_
  obtain ⟨hb, hn⟩ := hT β hβ
  have hne := hp.2 β hb hn
  have he : -β ∈ posSet R p ↔ β ∉ posSet R p := by
    rw [mem_posSet_iff, mem_posSet_iff, neg_mem_rootSet_iff hR, inner_neg_left, neg_pos]
    simp only [hb, true_and, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hne)
  simp only [he, ite_not, rhoShift, neg_neg, inner_neg_left, inner_neg_right,
    restrictedCoroot, restrictedRoot, map_neg, map_smul, smul_eq_mul, ofReal_neg, ofReal_mul,
    mul_neg]

omit [FiniteDimensional ℝ E] in
/-- Each opposite-root shift has a normalized real analytic germ. -/
theorem rhoShift_spec (hx : ∀ β ∈ T, ∀ n : ℤ, x β ≠ n) (N : E → ℕ)
    (α : E) (hα : α ∈ T.image Neg.neg) :
    AnalyticAt ℝ (rhoShift N x α) 0 ∧ rhoShift N x α 0 = 1 := by
  have h : -α ∈ T := by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    simpa using hβ
  have ha := analyticAt_rhoCorrection (N (-α)) (hx _ h)
  have hu := (rhoCorrection_spec (N (-α)) (hx _ h)).1
  have hr : AnalyticAt ℝ (fun t : ℝ => -(I * (((2 / ⟪α, α⟫ : ℝ) : ℂ) * t))) 0 :=
    (analyticAt_const.mul (analyticAt_const.mul (ofRealCLM.analyticAt 0))).neg
  exact ⟨ha.restrictScalars.comp_of_eq hr (by simp), by simp [rhoShift, hu]⟩

private theorem product_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hT : ∀ β ∈ T, β ∈ R ∧ restrictedRoot a β ≠ 0) (hx : ∀ β ∈ T, ∀ n : ℤ, x β ≠ n)
    (hsub : T.image Neg.neg ⊆ R) (hlev : LeviProductStatement.{v})
    (c : Family a) (hc : IsFamilyGerm R a c) :
    HasWeight R a (familyMul a (rhoChambers a T N x) c)
      (∑ L ∈ leviSpaces R a, rhoLeviCoefficient R a T N x L * weight R L (inducedFamily R L a c)) := by
  have hprod := (hlev R a hR ha _ hsub).1 _ (rhoShift_spec hx N)
  have hw := (hprod.2 c hc).2
  have he : cM R a (familyMul a (rhoChambers a T N x) c) =
      cM R a (correct a (T.image Neg.neg) (rhoShift N x) c) := by
    funext Λ
    unfold cM
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [familyMul, rhoChambers_eq_scalarChambers hR hT N x S hS, scalarChambers,
      correct, mul_one]
  unfold HasWeight
  rw [he]
  exact hw

/-- MW IX.5.4 (1)–(3) at the level of chamber products and traces, assuming the scalar
Levi product rule for the two weighted conclusions. -/
theorem rhoLeviExpansion : RhoLeviExpansionStatement.{u, v, w} := by
  intro E _ _ _ R a hR ha T N x hT hx
  have hsub : T.image Neg.neg ⊆ R := by
    intro α hα
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hα
    exact neg_mem_rootSet hR (hT _ hβ).1
  refine ⟨rhoChambers_eq_scalarChambers hR hT N x, hsub, rhoShift_spec hx N, fun hlev =>
    ⟨product_limit hR ha hT hx hsub hlev, ?_⟩⟩
  intro V _ _ A _ _ F tr I l hρ hn hc
  -- The inner product carries the off-wall approach into the domain of all denominators.
  have ht : Tendsto (innerSL ℝ (E := a)) (approach R a) (𝓝 0) := by
    simpa using ((innerSL ℝ (E := a)).continuous.tendsto 0).mono_left
      (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have ht' : Tendsto (innerSL ℝ (E := a)) (approach R a)
      (𝓝[{Λ | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [show ∀ᶠ z in approach R a, OffWalls R a (innerSL ℝ z) from
      self_mem_nhdsWithin] with z hz S hS
    exact theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl R) hS hz
  have hw := product_limit (N := N) hR ha hT hx hsub hlev _ hc
  unfold HasWeight at hw
  unfold IntertwiningFamily.weightedCharacter coefficient
  apply Tendsto.limUnder_eq
  refine (hw.comp ht').congr' ?_
  -- Use one neighborhood for the trace identity in all the finitely many chambers.
  have hall : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a,
      F.RhoNonvanishing S l Λ := (Filter.eventually_all_finset _).2 hn
  filter_upwards [ht.eventually hall] with z hz
  simp only [Function.comp_apply, cM]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [F.traceFamily_eq tr I (hz S hS), hρ S hS]
  rfl

end Langlands.Stabilization.Local.Archimedean
