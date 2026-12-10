import Langlands.Covering.CentralCoverRelativeChamberBound
import Langlands.Covering.CentralCoverNestedSplitSections
import Langlands.Covering.CentralCoverAutomorphicCuspidalRapidDecay
import Langlands.Global.AdelicCuspidalExponentLineBound

/-! Boundedness of a negative relatively cuspidal exponent on a covering Levi chamber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TensorProduct Multiplicative
open scoped Classical CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus AdelicSiegelFactors RepresentationGrowth
open StandardParabolicFamily AdelicSubgroupPoints

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B₀" => (Subtype.mk ∅ (empty_subset (simpleRelativeRoots fam.i fam.ν)) : Idx)
local notation "aG" => positiveMap F G fam.T fam.i fam.T (𝟙 fam.T)
local notation "height" => adelicHeight F G rho

/-- A relatively cuspidal automorphic component with a negative exponent on the
missing simple coroot is bounded on the chamber of the one-root enlargement. -/
def CoverCuspidalExponentLineBoundStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  0 < N → ∀ (Ki : Subgroup (InfiniteAdelicGroupPoints F G)), CompactIwasawa.IsMaximalCompact Ki →
  ∀ (Q R : Idx) (β : relativeRoots fam.i), β.val ∉ Q.val → insert β.val Q.val = R.val →
  ∀ (Φ : Set (Vstar fam.T)),
    Submodule.span ℝ (((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' R.val) ∪ Φ) = ⊤ →
    Φ ⊆ corootAnnihilator fam.i fam.coroots R.val →
  ∀ (b : ℝ≥0ˣ) (B : ℝ), 0 ≤ B →
  ∀ (Ω : Set A) (K : Set E), IsCompact Ω → IsCompact K →
    Ω ⊆ ((map F (fam.P B₀) G (fam.p B₀)).toMonoidHom.range : Set A) →
  ∀ (Yf : Set Gf), IsCompact Yf →
  ∀ (sQ : CoverPositiveSplitSection fam π Q) (lam : ComplexCharacterParameter F (fam.P Q)) (f : E → ℂ),
    IsCoverAutomorphicFunctionOn hG hcalc π (j.coverCosetSubgroup Q) Ki rho f →
    j.IsCuspidalAlong Q f → HasCoverSplitExponent sQ.lift lam f →
    pair fam.T (fam.realExponent Q lam) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot β) < 0 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : E, π p ∈ Ω → ∀ (a : intrinsicSubgroup F fam.T) (H : V fam.T),
      cocharacterFunctional H = characterLog F fam.T.toGrp a.val →
      (∀ α ∈ R.val, b ≤ normCharacter F fam.T α a) → (∀ φ ∈ Φ, |pair fam.T φ H| ≤ B) →
      ∀ t : E, π t = aG a → ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf → ‖f (p * t * k)‖ ≤ C

set_option maxHeartbeats 4400000 in
theorem coverCuspidalExponentLineBound : j.CoverCuspidalExponentLineBoundStatement hπ hσ hG hcalc rho := by
  intro hN Ki hKi Q R β hβQ hins Φ hspan hΦR b B hB Ω K hΩ hK hΩP Yf hYf sQ lam f hf hcusp hexp hneg
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  have hT : IsSplitTorus fam.T.toGrp := fam.maximalSplit.1.1
  have hβR : β.val ∈ R.val := hins ▸ mem_insert _ _
  have hQR : Q ≤ R := fun x hx => hins ▸ mem_insert_of_mem _ hx
  obtain ⟨w, hwQ, hwR, hwβ, hwu⟩ := fam.exists_corootProjection hQR β hβR
  obtain ⟨ϖ, hϖβ, hϖα, ⟨cϖ, _, hϖlow⟩, hβspan⟩ := fam.exists_weightForm R hβR
  have hϖw : pair fam.T ϖ w = 1 := by
    have h0 : ∀ u ∈ Submodule.span ℝ (fam.coroots.realCorootsOf Q.val), pair fam.T ϖ u = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨α, hα, rfl⟩ := hx
        exact hϖα α (hQR hα) (fun h => hβQ (h ▸ hα))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul r x _ hx => rw [map_smul, hx, smul_zero]
    have h1 := h0 _ hwu
    rw [map_sub, hϖβ, sub_eq_zero] at h1
    exact h1.symm
  let δ := -pair fam.T (fam.realExponent Q lam) ((1 : ℝ) ⊗ₜ[ℤ] fam.coroots.coroot β)
  have hδ : 0 < δ := neg_pos.mpr hneg
  have hlamw : pair fam.T (fam.realExponent Q lam) w = -δ := by
    rw [hwβ _ (fam.realExponent_mem_corootAnnihilator Q lam)]
    simp only [δ, neg_neg]
  have hline (z : ℝ) := fam.exists_splitComponent_of_log Q (Submodule.smul_mem _ z hwQ)
  choose τ hτlog z hz hzmap using hline
  have hztor (r : ℝ) : z r = map F fam.T.toGrp (fam.P Q) (fam.torus Q ≫ fam.l Q) (τ r).val :=
    fam.eq_map_torus_of_map_parabolic_eq ((hzmap r).trans (by
      change map F fam.T.toGrp G (CommGroupScheme.groupHom (𝟙 fam.T) ≫ fam.i) (τ r).val = _
      rw [show CommGroupScheme.groupHom (𝟙 fam.T) = 𝟙 fam.T.toGrp from rfl, Category.id_comp]))
  let H₀ := realCharacterDualMap F fam.T.toGrp (fam.P Q) (fam.torus Q ≫ fam.l Q) (cocharacterFunctional w)
  have hzlog (r : ℝ) : characterLog F (fam.P Q) (z r) = r • H₀ := by
    rw [hztor, characterLog_map, hτlog]
    have hsm : cocharacterFunctional (F := F) (r • w) = r • cocharacterFunctional w := by
      apply AddMonoidHom.ext
      intro χ
      change pair fam.T (1 ⊗ₜ[ℤ] χ) (r • w) = r * pair fam.T (1 ⊗ₜ[ℤ] χ) w
      rw [map_smul, smul_eq_mul]
    rw [hsm, map_smul]
  let c (r : ℝ) : E := sQ.lift (ofAdd (r • H₀))
  have hcproj (r : ℝ) : π (c r) = aG (τ r) := by
    change π (sQ.lift (ofAdd (r • H₀))) = _
    rw [sQ.projects, ← hzlog, sQ.inv_log _ (hz r)]
    exact hzmap r
  have hinv (r : ℝ) : parameterPower F (fam.P Q) lam (z r) *
      parameterPower F (fam.P Q) (-lam) (z r) = 1 := by
    rw [← parameterPower_add, add_neg_cancel]
    simp [parameterPower]
  have hnormlam (r : ℝ) : ‖parameterPower F (fam.P Q) lam (z r)‖ = Real.exp (-δ * r) := by
    rw [hztor, norm_parameterPower_map_torus _ _ _ (r • w) (hτlog r)]
    congr 1
    change pair fam.T (fam.realExponent Q lam) (r • w) = _
    rw [map_smul, smul_eq_mul, hlamw]
    ring
  have hnormneg (r : ℝ) : ‖parameterPower F (fam.P Q) (-lam) (z r)‖ = Real.exp (δ * r) := by
    have h := congrArg norm (hinv r)
    rw [norm_mul, hnormlam, norm_one] at h
    have hN : ‖parameterPower F (fam.P Q) (-lam) (z r)‖ = 1 / Real.exp (-δ * r) := by
      rw [eq_div_iff (Real.exp_pos _).ne', mul_comm]
      exact h
    rw [hN, one_div, ← Real.exp_neg, neg_mul, neg_neg]
  obtain ⟨n, hn⟩ := hexp
  let Bb := max 0 (-Real.log ((b : ℝ≥0) : ℝ))
  have hBb : 0 ≤ Bb := le_max_left _ _
  obtain ⟨Mi, hMi, hinterp⟩ := Langlands.Analysis.exists_exp_mul_norm_eval_le_sum n hδ (-(cϖ * Bb))
  have hspanQ : Submodule.span ℝ (((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' Q.val) ∪
      insert ϖ Φ) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    have hsub : insert ϖ ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' (R.val \ {β.val})) ⊆
        ((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' Q.val) ∪ insert ϖ Φ := by
      rintro _ (rfl | ⟨α, ⟨hαR, hαβ⟩, rfl⟩)
      · exact Or.inr (mem_insert _ _)
      · refine Or.inl ⟨α, ?_, rfl⟩
        rw [← hins] at hαR
        exact hαR.resolve_left hαβ
    rintro _ (⟨α, hα, rfl⟩ | hφ)
    · by_cases hαβ : α = β.val
      · subst hαβ
        exact Submodule.span_mono hsub hβspan
      · have hαQ : α ∈ Q.val := by rw [← hins] at hα; exact hα.resolve_left hαβ
        exact Submodule.subset_span (Or.inl ⟨α, hαQ, rfl⟩)
    · exact Submodule.subset_span (Or.inr (mem_insert_of_mem _ hφ))
  obtain ⟨r, hr, hder⟩ := exists_coverAutomorphicDerivativeHeightBound hπ hG hcalc rho
    fam.connectedReductive hKi hN hf
  have hbase : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * height (π x) ^ r := by
    obtain ⟨C, hC, h⟩ := hder 1
    refine ⟨C, hC, fun x => ?_⟩
    obtain ⟨t, ht⟩ := hf.2.1.2.1 x
    have he := h x
    rw [coverEnvelopingValue_of_slice hcalc hπ hf.2.1 1 ht, map_one, Module.End.one_apply, ht.apply_one] at he
    exact he
  obtain ⟨CB, hCB, hBound⟩ := j.coverRelativeChamberBound hπ hσ hG hcalc rho hN Q (insert ϖ Φ) hspanQ b
    (max B n) (hB.trans (le_max_left _ _)) Ω K hΩ hK hΩP Yf hYf f (fun _ => f) r hr hbase
    (fun _ => ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ => by simp⟩) (fun _ => hf.2.1)
    (fun _ => hf.1) (fun α => hcusp _ (fam.removeSimpleRoot_lt Q α.property))
    (fun _ s => hder (adelicDirectionalWordEnveloping hG s))
  refine ⟨Mi * ((n + 1) * (CB * Real.exp (δ * n))), by positivity, ?_⟩
  intro p hp a H hH hlo hΦ t ht k hk hxY
  let h := pair fam.T ϖ H
  have hlog (α : characterLattice fam.T) :
      logNormHom F fam.T a.val α = pair fam.T ((1 : ℝ) ⊗ₜ[ℤ] α) H := by
    rw [← cocharacterFunctional_apply, hH]
    rfl
  have hh : -(cϖ * Bb) ≤ h := by
    refine hϖlow H Bb hBb fun α hα => ?_
    rw [← hlog]
    have hb0 : 0 < ((b : ℝ≥0) : ℝ) := by exact_mod_cast b.ne_zero.bot_lt
    have hlower : Real.log ((b : ℝ≥0) : ℝ) ≤ logNormHom F fam.T a.val α :=
      Real.log_le_log hb0 (by exact_mod_cast Units.val_le_val.mpr (hlo α hα))
    have : -Real.log ((b : ℝ≥0) : ℝ) ≤ Bb := le_max_right _ _
    linarith
  let a' (r : ℝ) := τ r * (τ (-h) * a)
  let t' (r : ℝ) := c r * (c (-h) * t)
  have ht' (r : ℝ) : π (t' r) = aG (a' r) := by
    simp only [t', a', map_mul, hcproj, ht]
  have ht'h : t' h = t := by
    change sQ.lift (ofAdd (h • H₀)) * (sQ.lift (ofAdd ((-h) • H₀)) * t) = t
    rw [← mul_assoc, ← map_mul, ← ofAdd_add, ← add_smul, add_neg_cancel, zero_smul, ofAdd_zero, map_one,
      one_mul]
  have ha'log (r : ℝ) : characterLog F fam.T.toGrp (a' r).val =
      cocharacterFunctional (r • w + ((-h) • w + H)) := by
    simp only [a', Subgroup.coe_mul, characterLog_mul, hτlog, hH, cocharacterFunctional_add]
  have hpQ : π p ∈ adelicPoints F G (standardParabolic fam.i fam.ν Q.val) := by
    obtain ⟨y, hy⟩ := fam.range_map_le_of_le (Q := B₀) (P := Q) (empty_subset _) (hΩP hp)
    rw [← hy, ← (fam.isCompatible Q).parabolic_eq]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  let e₀ := p * ((c (-h) * t) * k)
  have hkey (r : ℝ) : f (c r * e₀) = f (p * t' r * k) := by
    have hc := coverPositiveSplit_isLiftedLeviNormalizingPoint fam Q hπ (sQ.lift_mem (ofAdd (r • H₀)))
    change f (c r * (p * ((c (-h) * t) * k))) = _
    rw [j.leviNormalizing_swap hπ hσ hc hpQ hf.1]
    simp only [t', c, mul_assoc]
  obtain ⟨q, hqdeg, hqeval⟩ := Langlands.Analysis.exists_polynomial_natDegree_le_eval_smul (hn e₀) H₀
  have hq (r : ℝ) : f (p * t' r * k) * parameterPower F (fam.P Q) (-lam) (z r) = q.eval (r : ℂ) := by
    rw [← hkey, ← hqeval]
    simp only [parameterPower, hzlog, map_neg, LinearMap.neg_apply, c]
  have hnode (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ‖q.eval ((i : ℕ) : ℂ)‖ ≤ CB * Real.exp (δ * n) := by
    have hqi := hq i
    push_cast at hqi
    rw [← hqi, norm_mul, hnormneg]
    have hin : (i : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hloi : ∀ α ∈ Q.val, b ≤ normCharacter F fam.T α (a' i) := by
      intro α hα
      have hτ1 (r : ℝ) : normCharacter F fam.T α (τ r) = 1 := by
        have h0 : Real.log ((normCharacter F fam.T α (τ r) : ℝ≥0) : ℝ) = 0 := by
          change characterLog F fam.T.toGrp (τ r).val α = 0
          rw [hτlog, cocharacterFunctional_apply, map_smul, smul_eq_mul, ← eval_eq_pair,
            (mem_rootAnnihilator _ _).mp hwQ α hα, mul_zero]
        have hpos : (0 : ℝ) < ((normCharacter F fam.T α (τ r) : ℝ≥0) : ℝ) := by
          exact_mod_cast (normCharacter F fam.T α (τ r)).ne_zero.bot_lt
        exact Units.ext (NNReal.eq (by simpa using Real.eq_one_of_pos_of_log_eq_zero hpos h0))
      simpa only [a', Subgroup.coe_mul, map_mul, hτ1, one_mul] using hlo α (hQR hα)
    have hΦi : ∀ φ ∈ insert ϖ Φ, |pair fam.T φ ((i : ℝ) • w + ((-h) • w + H))| ≤ max B n := by
      rintro φ (rfl | hφ)
      · rw [map_add, map_add, map_smul, map_smul, hϖw, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        change |(i : ℝ) + (-h + h)| ≤ _
        rw [neg_add_cancel, add_zero, abs_of_nonneg (Nat.cast_nonneg _)]
        exact hin.trans (le_max_right _ _)
      · rw [map_add, map_add, map_smul, map_smul, hwR φ (hΦR hφ), smul_zero, smul_zero, zero_add, zero_add]
        exact (hΦ φ hφ).trans (le_max_left _ _)
    have hfini : finite F G (π (p * t' i * k)) ∈ Yf := by
      simpa only [map_mul, ht', ht, finite_positiveMap F G fam.T fam.i fam.T (𝟙 fam.T) hT, mul_one] using hxY
    have hreg := hBound p hp (a' i) _ (ha'log i).symm hloi hΦi (t' i) (ht' i) k hk hfini
    exact mul_le_mul hreg (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hin hδ.le)) (Real.exp_pos _).le hCB
  have hval : f (p * t * k) = parameterPower F (fam.P Q) lam (z h) * q.eval (h : ℂ) := by
    rw [← hq h, ht'h, mul_left_comm, hinv, mul_one]
  rw [hval, norm_mul, hnormlam]
  calc
    Real.exp (-δ * h) * ‖q.eval (h : ℂ)‖
        ≤ Mi * ∑ i ∈ Finset.range (n + 1), ‖q.eval ((i : ℕ) : ℂ)‖ := hinterp q hqdeg h hh
    _ ≤ Mi * ∑ _i ∈ Finset.range (n + 1), CB * Real.exp (δ * n) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hnode) hMi
    _ = Mi * ((n + 1) * (CB * Real.exp (δ * n))) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
