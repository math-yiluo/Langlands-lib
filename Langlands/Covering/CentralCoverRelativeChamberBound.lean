import Langlands.Covering.CentralCoverShiftedMaximalDecay

/-! Combining single-root decay estimates on a relative chamber. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set TensorProduct
open scoped Classical CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus AdelicSiegelFactors RepresentationGrowth WeightedSiegel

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
local notation "W" => smoothModel F d
local notation "Jw" => Fin (Module.finrank ℝ W)
local notation "basisG" => Module.finBasis ℝ W

omit [IsTopologicalGroup E] in
private theorem rootDecay_pow_exp (α : characterLattice fam.T) (a : intrinsicSubgroup F fam.T) (n : ℕ) :
    relativeCharacterDecay (𝟙 fam.T) α a ^ n =
      Real.exp (-(n : ℝ) / (Module.finrank ℚ F : ℝ) * logNormHom F fam.T a.val α) := by
  have hpos : 0 < ((normCharacter F fam.T α a : ℝ≥0) : ℝ) := by
    exact_mod_cast (normCharacter F fam.T α a).ne_zero.bot_lt
  rw [relativeCharacterDecay, Category.id_comp, Real.rpow_def_of_pos hpos, ← Real.exp_nat_mul]
  change Real.exp (_ * (Real.log _ * _)) = Real.exp (_ * Real.log _)
  congr 1
  ring

/-- A moderate-growth covering function is bounded on a relative chamber if its
difference from a function with vanishing maximal constant term is bounded for each
simple root. The latter functions have derivative bounds with a common height exponent. -/
def CoverRelativeChamberBoundStatement : Prop :=
  have := hπ
  have := hσ
  have := ‹IsTopologicalGroup E›
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  0 < N → ∀ (J : Idx) (Φ : Set (Vstar fam.T)),
  Submodule.span ℝ (((fun α : characterLattice fam.T => (1 : ℝ) ⊗ₜ[ℤ] α) '' J.val) ∪ Φ) = ⊤ →
  ∀ (b : ℝ≥0ˣ) (B : ℝ), 0 ≤ B →
  ∀ (Ω : Set A) (K : Set E), IsCompact Ω → IsCompact K →
    Ω ⊆ ((map F (fam.P B₀) G (fam.p B₀)).toMonoidHom.range : Set A) →
  ∀ (Yf : Set Gf), IsCompact Yf →
  let boundedBy (f : E → ℂ) (C : ℝ) := ∀ p : E, π p ∈ Ω →
    ∀ (a : intrinsicSubgroup F fam.T) (H : V fam.T),
    cocharacterFunctional H = characterLog F fam.T.toGrp a.val →
    (∀ α ∈ J.val, b ≤ normCharacter F fam.T α a) →
    (∀ φ ∈ Φ, |pair fam.T φ H| ≤ B) →
    ∀ t : E, π t = aG a → ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf → ‖f (p * t * k)‖ ≤ C
  ∀ (f : E → ℂ) (g : J.val → E → ℂ) (r : ℝ), 0 ≤ r →
  (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * height (π x) ^ r) →
  (∀ α, ∃ C : ℝ, 0 ≤ C ∧ boundedBy (f - g α) C) →
  ∀ (hg : ∀ α, IsSmoothFunction π (g α)),
  (∀ α, IsLeftInvariantUnder (j.coverCosetSubgroup J) (g α)) →
  (∀ α, j.constantTerm (fam.removeSimpleRoot J α.val) (g α) = 0) →
  (∀ (α : J.val) (s : List W), ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    ‖coverEnvelopingValue hcalc (hg α) (adelicDirectionalWordEnveloping hG s) x‖ ≤
      C * height (π x) ^ r) →
  ∃ C : ℝ, 0 ≤ C ∧ boundedBy f C

set_option maxHeartbeats 3200000 in
theorem coverRelativeChamberBound : j.CoverRelativeChamberBoundStatement hπ hσ hG hcalc rho := by
  intro hN J Φ hspan b B hB Ω K hΩ hK hΩP Yf hYf boundedBy f g r hr hf hdiff hg hgJ hgCT hgrowth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  have hJf := (fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν).subset J.property
  let : Fintype J.val := hJf.fintype
  let logRoot (a : intrinsicSubgroup F fam.T) (α : characterLattice fam.T) := logNormHom F fam.T a.val α
  let B₀' := max B (-Real.log ((b : ℝ≥0) : ℝ))
  obtain ⟨A₀, e, hA₀, he, hA⟩ := fam.exists_regionHeight_bound rho hN J.val Φ hspan b
  let D := (Module.finrank ℚ F : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (D * (e * r))
  have hn' : e * r ≤ (n : ℝ) / D := (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hn.le)
  obtain ⟨Hc, hHc, hheight⟩ := StandardParabolicFamily.exists_compact_factors_height_bound rho hN Ω (π '' K) hΩ
    (hK.image hπ.isCoveringMap.continuous)
  let A₁ := A₀ * Real.exp (e * B₀')
  have hA₁ : 0 < A₁ := mul_pos (zero_lt_one.trans_le hA₀) (Real.exp_pos _)
  have height_pos (x : A) : 0 < height x := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN x)
  obtain ⟨Mf, hMf, hMfBound⟩ := hf
  choose Cd hCd hCdBound using hdiff
  have hEach (α : J.val) : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : E, π p ∈ Ω →
      ∀ a : intrinsicSubgroup F fam.T, (∀ β ∈ J.val, b ≤ normCharacter F fam.T β a) →
      ∀ t : E, π t = aG a → ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf →
        ‖g α (p * t * k)‖ ≤ C * relativeCharacterDecay (𝟙 fam.T) α.val a ^ n * height (aG a) ^ r := by
    obtain ⟨L, hL, hgL⟩ := (hg α).2.2
    choose Cw hCw hW using fun w : Fin n → Jw => hgrowth α ((List.ofFn w).map basisG)
    let C₀ := ∑ w, Cw w
    have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun w _ => hCw w
    have hWord (s : List Jw) (hs : s.length = n) (x : E) :
        ‖coverEnvelopingValue hcalc (hg α) (adelicDirectionalWordEnveloping hG (s.map basisG)) x‖ ≤
          C₀ * height (π x) ^ r := by
      let w : Fin n → Jw := fun i => s.get (Fin.cast hs.symm i)
      have heq : List.ofFn w = s := by subst n; exact List.ofFn_get s
      rw [← heq]
      exact (hW w x).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := Cw) (fun w _ => hCw w) (Finset.mem_univ _))
        (Real.rpow_nonneg (height_pos _).le _))
    obtain ⟨C, hC, hBound⟩ := j.coverShiftedMaximalDecay hπ hσ hG hcalc rho
      hN J α.val α.property b n r hr Ω K hΩ hK hΩP Yf hYf L hL
    refine ⟨C * C₀, mul_nonneg hC hC₀, fun p hp a ha t ht k hk hx => ?_⟩
    refine (hBound (g α) (hg α) (hgJ α) hgL (hgCT α) C₀ hC₀ hWord p hp a ha t ht k hk hx).trans_eq ?_
    ring
  choose Cg hCg hCgBound using hEach
  let Cbase := Mf * (Hc * A₁) ^ r
  let Croot (α : J.val) := Cg α * A₁ ^ r + Cd α
  have hCbase : 0 ≤ Cbase :=
    mul_nonneg hMf (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hHc) hA₁.le) _)
  have hCroot (α : J.val) : 0 ≤ Croot α :=
    add_nonneg (mul_nonneg (hCg α) (Real.rpow_nonneg hA₁.le _)) (hCd α)
  refine ⟨Cbase + ∑ α, Croot α, add_nonneg hCbase (Finset.sum_nonneg fun α _ => hCroot α), ?_⟩
  intro p hp a H hH hlo hΦ t ht k hk hx
  let x := p * t * k
  let tlog : Option J.val → ℝ := fun α => α.elim 0 (logRoot a ∘ Subtype.val)
  obtain ⟨sel, _, hsel⟩ := Finset.exists_max_image Finset.univ tlog ⟨none, Finset.mem_univ _⟩
  have hsel₀ : 0 ≤ tlog sel := hsel none (Finset.mem_univ _)
  have hselJ : ∀ α ∈ J.val, logRoot a α ≤ tlog sel := fun α hα =>
    hsel (some ⟨α, hα⟩) (Finset.mem_univ _)
  have hA' : height (aG a) ≤ A₁ * Real.exp (e * tlog sel) := by
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    exact hA a H B (tlog sel) hH hB hsel₀ hlo hselJ hΦ
  cases sel with
  | none =>
    have htorus : height (aG a) ≤ A₁ := by simpa [tlog] using hA'
    have hHx : height (π x) ≤ Hc * A₁ := by
      refine (show height (π x) ≤ Hc * height (aG a) from ?_).trans
        (mul_le_mul_of_nonneg_left htorus (zero_le_one.trans hHc))
      simpa only [x, map_mul, ht] using hheight (π p) hp (aG a) (π k) ⟨k, hk, rfl⟩
    exact ((hMfBound x).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (height_pos _).le hHx hr)
      hMf)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun α _ => hCroot α))
  | some α =>
    let z := logRoot a α.val
    have hz : 0 ≤ z := hsel₀
    have hExp : relativeCharacterDecay (𝟙 fam.T) α.val a ^ n * height (aG a) ^ r ≤ A₁ ^ r := by
      have hh := Real.rpow_le_rpow (height_pos _).le hA' hr
      change height (aG a) ^ r ≤ (A₁ * Real.exp (e * z)) ^ r at hh
      rw [Real.mul_rpow hA₁.le (Real.exp_pos _).le, ← Real.exp_mul] at hh
      rw [rootDecay_pow_exp]
      change Real.exp (-(n : ℝ) / D * z) * height (aG a) ^ r ≤ A₁ ^ r
      calc
        _ ≤ Real.exp (-(n : ℝ) / D * z) * (A₁ ^ r * Real.exp (e * z * r)) :=
          mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
        _ = A₁ ^ r * Real.exp ((e * r - (n : ℝ) / D) * z) := by
          rw [← mul_assoc, mul_comm (Real.exp _) (A₁ ^ r), mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ A₁ ^ r * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn') hz))
          (Real.rpow_nonneg hA₁.le _)
        _ = _ := mul_one _
    have hgx : ‖g α x‖ ≤ Cg α * A₁ ^ r := by
      refine (hCgBound α p hp a hlo t ht k hk hx).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hExp (hCg α)
    have hdx : ‖f x - g α x‖ ≤ Cd α := hCdBound α p hp a H hH hlo hΦ t ht k hk hx
    calc
      ‖f x‖ = ‖g α x + (f x - g α x)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ Croot α := (norm_add_le _ _).trans (add_le_add hgx hdx)
      _ ≤ Cbase + ∑ β, Croot β :=
        (Finset.single_le_sum (f := Croot) (fun β _ => hCroot β) (Finset.mem_univ α)).trans
          (le_add_of_nonneg_left hCbase)

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
