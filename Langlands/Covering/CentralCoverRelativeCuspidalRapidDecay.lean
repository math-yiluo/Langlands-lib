import Langlands.Covering.CentralCoverMaximalUnipotentDecay
import Langlands.Covering.CentralCoverRelativeCuspidalConstantTerm
import Langlands.Global.AdelicRelativeCuspidalRapidDecay

/-! # Rapid decay of relatively cuspidal covering functions -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global Langlands.LinearAlgebra.RationalSpan
open Langlands.Automorphic.GroupSchemeFunctions
open AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus AdelicSiegelFactors
open RepresentationGrowth StandardParabolicFamily WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (rT : T₀ ⟶ 𝓕.T)
  {d N : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG) (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "W" => smoothModel F d
local notation "J" => Fin (Module.finrank ℝ W)
local notation "basisG" => Module.finBasis ℝ W
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "B₀" => (Subtype.mk ∅ (empty_subset Δ) : Idx)
local notation "aG" => positiveMap F G 𝓕.T 𝓕.i T₀ rT
local notation "height" => adelicHeight F G rho
local notation "heightE" => fun x : E => height (π x)
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)

private theorem relativeCharacterDecay_pow_exp (α : characterLattice 𝓕.T)
    (a : intrinsicSubgroup F T₀) (n : ℕ) :
    relativeCharacterDecay rT α a ^ n =
      Real.exp (-(n : ℝ) / (Module.finrank ℚ F : ℝ) * logNormHom F T₀ a.val (rT ≫ α)) := by
  have hpos : 0 < ((normCharacter F T₀ (rT ≫ α) a : ℝ≥0) : ℝ) := by
    exact_mod_cast (normCharacter F T₀ (rT ≫ α) a).ne_zero.bot_lt
  rw [relativeCharacterDecay, Real.rpow_def_of_pos hpos, ← Real.exp_nat_mul]
  change Real.exp (_ * (Real.log _ * _)) = Real.exp (_ * Real.log _)
  congr 1
  ring

/-- In a weak positive chamber with bounded complementary log coordinates, a common
polynomial bound for covering derivative words gives uniform relative cuspidal rapid decay. -/
def CoverRelativeCuspidalRapidDecayStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π → IsRationalLift π σ → IsSplitTorus T₀.toGrp → 0 < N →
  ∀ (P : Idx) (Zχ : Set (characterLattice T₀)),
    ratSpan (((fun α : characterLattice 𝓕.T => rT ≫ α) '' Δ) ∪ Zχ) = ⊤ →
  ∀ (b : ℝ≥0ˣ) (B : ℝ), 0 ≤ B →
  ∀ (Ω : Set A) (K : Set E), IsCompact Ω → IsCompact K →
    Ω ⊆ ((map F (𝓕.P B₀) G (𝓕.p B₀)).toMonoidHom.range : Set A) →
  ∀ (Yf : Set Gf), IsCompact Yf → ∀ (L : Subgroup E), IsFiniteLevelSubgroup π L →
  ∀ (I : Type w) (f : I → E → ℂ) (size : I → ℝ), (∀ q, 0 ≤ size q) →
  ∀ (hf : ∀ q, IsSmoothFunction π (f q)),
  (∀ q, IsLeftInvariantUnder Λ (f q)) →
  (∀ q, IsLeftInvariantUnder (j.lift P).range (f q)) →
  (∀ q, IsRightInvariantUnder L (f q)) →
  (∀ q, j.IsCuspidalAlong P (f q)) →
  ∀ R : ℝ, 0 ≤ R →
  (∀ s : List W, ∃ C : ℝ, 0 ≤ C ∧ ∀ q x,
    ‖coverEnvelopingValue hcalc (hf q) (adelicDirectionalWordEnveloping hG s) x‖ ≤
      C * heightE x ^ R * size q) →
  ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q (p : E), π p ∈ Ω →
    ∀ a ∈ weakSimpleRootChamber F T₀ 𝓕.T rT G 𝓕.i 𝓕.ν b,
    (∀ χ ∈ Zχ, |logNormHom F T₀ a.val χ| ≤ B) →
    (∀ α ∈ Δ \ P.val, |logNormHom F T₀ a.val (rT ≫ α)| ≤ B) →
    ∀ t : E, π t = aG a →
    ∀ k ∈ K, finite F G (π (p * t * k)) ∈ Yf →
    ‖f q (p * t * k)‖ * heightE (p * t * k) ^ m ≤ C * size q

theorem coverRelativeCuspidalRapidDecay :
    CoverRelativeCuspidalRapidDecayStatement.{u, v, w} j rT hG hcalc rho := by
  intro hπ hσ hT₀ hN
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let (v : NumberField.InfinitePlace F) : FiniteDimensional ℝ v.Completion := inferInstance
  intro P Zχ hspan b B hB Ω K hΩ hK hΩB Yf hYf L hL I f size hsize hf hfR hfU hfL hCusp R hR hGrowth m
  let logRoot (a : intrinsicSubgroup F T₀) (α : characterLattice 𝓕.T) :=
    logNormHom F T₀ a.val (rT ≫ α)
  have hPf : P.val.Finite :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).subset P.2
  let : Fintype P.val := hPf.fintype
  let B₁ := max B (-Real.log ((b : ℝ≥0) : ℝ))
  have hB₁ : 0 ≤ B₁ := hB.trans (le_max_left _ _)
  obtain ⟨C₀, r, hC₀, hr, htorus⟩ := adelicPositiveTorusLogHeightBound
    (CommGroupScheme.groupHom rT ≫ 𝓕.i) rho _ hT₀ hspan hN
  have hAheight (a : intrinsicSubgroup F T₀)
      (ha : a ∈ weakSimpleRootChamber F T₀ 𝓕.T rT G 𝓕.i 𝓕.ν b)
      (hz : ∀ χ ∈ Zχ, |logNormHom F T₀ a.val χ| ≤ B)
      (hOutside : ∀ α ∈ Δ \ P.val, |logRoot a α| ≤ B)
      (s : ℝ) (hs : 0 ≤ s) (hP : ∀ α ∈ P.val, logRoot a α ≤ s) :
      height (aG a) ≤ (C₀ * Real.exp (r * B₁)) * Real.exp (r * s) := by
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    refine htorus a (B₁ + s) (add_nonneg hB₁ hs) ?_
    rintro χ (⟨α, hα, rfl⟩ | hχ)
    · by_cases hαP : α ∈ P.val
      · have hb0 : 0 < ((b : ℝ≥0) : ℝ) := by exact_mod_cast b.ne_zero.bot_lt
        have hlower : Real.log ((b : ℝ≥0) : ℝ) ≤ logRoot a α :=
          Real.log_le_log hb0 (by exact_mod_cast Units.val_le_val.mpr (ha α hα))
        apply abs_le.mpr
        refine ⟨?_, (hP α hαP).trans (le_add_of_nonneg_left hB₁)⟩
        have hbB : -Real.log ((b : ℝ≥0) : ℝ) ≤ B₁ := le_max_right _ _
        linarith
      · exact (hOutside α ⟨hα, hαP⟩).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hs))
    · exact (hz χ hχ).trans ((le_max_left _ _).trans (le_add_of_nonneg_right hs))
  let D := (Module.finrank ℚ F : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr Module.finrank_pos
  let e := R + (m : ℝ)
  have he : 0 ≤ e := add_nonneg hR (Nat.cast_nonneg _)
  obtain ⟨n, hn⟩ := exists_nat_gt (D * (r * e))
  have hn' : r * e ≤ (n : ℝ) / D :=
    (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hn.le)
  have hFiniteWords := fun w : Fin n → J => hGrowth ((List.ofFn w).map basisG)
  choose Cw hCw hw using hFiniteWords
  let Wn := ∑ w, Cw w
  have hWn : 0 ≤ Wn := Finset.sum_nonneg fun w _ => hCw w
  have hWord (s : List J) (hs : s.length = n) (q : I) (x : E) :
      ‖coverEnvelopingValue hcalc (hf q) (adelicDirectionalWordEnveloping hG (s.map basisG)) x‖ ≤
        Wn * heightE x ^ R * size q := by
    let w : Fin n → J := fun k => s.get (Fin.cast hs.symm k)
    have hws : List.ofFn w = s := by
      subst n
      exact List.ofFn_get s
    rw [← hws]
    exact (hw w q x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := Cw) (fun w _ => hCw w) (Finset.mem_univ _))
        (Real.rpow_nonneg (zero_le_one.trans (one_le_adelicHeight F G rho hN (π x))) _)) (hsize q))
  have hdecay (α : P.val) :=
    let M := 𝓕.omitSimpleRoot α.val
    let u := 𝓕.iU M ≫ 𝓕.p M
    let hgeom := (𝓕.isUnipotentRadical M).isGeometricUnipotentRadical
    let ⟨dU, hU⟩ := Classical.indefiniteDescription _
      (Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension (𝓕.U M).X.left _
        (𝓕.U M).X.hom hgeom.2.1 hgeom.2.2.1)
    coverMaximalUnipotentDecay u hG hcalc 𝓕.i 𝓕.ν rT (dU := dU) hπ
      𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic hU hgeom.2.2.1 hgeom.2.2.2.1
      α.val (P.2 α.2) (𝓕.range_radical_eq_standardUnipotent M)
      (j.representedRadicalLift M) (j.isLift_representedRadicalLift M) Ω hΩ
      (fun _ hp => 𝓕.minimalParabolic_adelicImage_le_normalizer_radical M (hΩB hp))
      Yf hYf L hL b n K hK
  choose K' hK' hKin Cα hCα hiter using hdecay
  have hcompact : ∀ α : P.val, ∃ Eα : ℝ, 1 ≤ Eα ∧ ∀ p ∈ Ω, ∀ a : A, ∀ k ∈ π '' K' α,
      height (p * a * k) ≤ Eα * height a :=
    fun α => exists_compact_factors_height_bound rho hN Ω _ hΩ
      ((hK' α).image hπ.isCoveringMap.continuous)
  choose Eα hEα hE using hcompact
  let Dα (α : P.val) := Eα α * (C₀ * Real.exp (r * B₁))
  have hDα (α : P.val) : 0 < Dα α :=
    mul_pos (zero_lt_one.trans_le (hEα α)) (mul_pos (zero_lt_one.trans_le hC₀) (Real.exp_pos _))
  obtain ⟨E₀, hE₀, hEbase⟩ := exists_compact_factors_height_bound rho hN Ω (π '' K)
    hΩ (hK.image hπ.isCoveringMap.continuous)
  let D₀ := E₀ * (C₀ * Real.exp (r * B₁))
  have hD₀ : 0 < D₀ :=
    mul_pos (zero_lt_one.trans_le hE₀) (mul_pos (zero_lt_one.trans_le hC₀) (Real.exp_pos _))
  obtain ⟨Cbase, hCbase, hEmpty⟩ := hGrowth []
  have hbase (q : I) (x : E) : ‖f q x‖ ≤ Cbase * heightE x ^ R * size q := by
    have h := hEmpty q x
    change ‖coverEnvelopingValue hcalc (hf q) 1 x‖ ≤ _ at h
    obtain ⟨slice, hslice⟩ := (hf q).2.1 x
    rw [coverEnvelopingValue_of_slice hcalc hπ (hf q) 1 hslice, map_one, Module.End.one_apply] at h
    have h₁ := hslice.self_of_nhds 1 (by simp only [map_one])
    rw [mul_one] at h₁
    rwa [h₁]
  let Base := Cbase * D₀ ^ e
  let Tail (α : P.val) := Cα α * Wn * Dα α ^ e
  have hBase : 0 ≤ Base := mul_nonneg hCbase (Real.rpow_nonneg hD₀.le _)
  have hTail (α : P.val) : 0 ≤ Tail α :=
    mul_nonneg (mul_nonneg (hCα α) hWn) (Real.rpow_nonneg (hDα α).le _)
  refine ⟨Base + ∑ α, Tail α, add_nonneg hBase (Finset.sum_nonneg fun α _ => hTail α), ?_⟩
  intro q p hp a ha hza hOutside t ht k hk hx
  let lb : Option P.val → ℝ := fun α => α.elim 0 (fun x => logRoot a x.val)
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ lb ⟨none, Finset.mem_univ _⟩
  have hmax₀ : 0 ≤ lb s := hs none (Finset.mem_univ _)
  have hmaxP : ∀ α ∈ P.val, logRoot a α ≤ lb s := fun α hα =>
    hs (some ⟨α, hα⟩) (Finset.mem_univ _)
  have hha := hAheight a ha hza hOutside (lb s) hmax₀ hmaxP
  let x := p * t * k
  have hxH : 0 < heightE x := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN (π x))
  have hpx (k' : E) : π (p * t * k') = π p * aG a * π k' := by
    rw [map_mul, map_mul, ht]
  cases s with
  | none =>
    have hha' : height (aG a) ≤ C₀ * Real.exp (r * B₁) := by
      simpa only [lb, Option.elim_none, mul_zero, Real.exp_zero, mul_one] using hha
    have hdx : heightE x ≤ D₀ := by
      change height (π (p * t * k)) ≤ _
      rw [hpx]
      exact (hEbase (π p) hp _ (π k) ⟨k, hk, rfl⟩).trans
        (mul_le_mul_of_nonneg_left hha' (zero_le_one.trans hE₀))
    calc
      ‖f q x‖ * heightE x ^ m ≤ Cbase * heightE x ^ R * size q * heightE x ^ m :=
        mul_le_mul_of_nonneg_right (hbase q x) (pow_nonneg hxH.le _)
      _ = Cbase * heightE x ^ e * size q := by
        rw [show e = R + (m : ℝ) by rfl, Real.rpow_add hxH, Real.rpow_natCast]
        ring
      _ ≤ Base * size q := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxH.le hdx he) hCbase) (hsize q)
      _ ≤ (Base + ∑ α, Tail α) * size q :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun α _ => hTail α)) (hsize q)
  | some α =>
    let s := logRoot a α.val
    have hs₀ : 0 ≤ s := hmax₀
    let H := Dα α * Real.exp (r * s)
    have hH : 0 < H := mul_pos (hDα α) (Real.exp_pos _)
    have hHcap (k' : E) (hk' : k' ∈ K' α) : heightE (p * t * k') ≤ H := by
      change height (π (p * t * k')) ≤ H
      rw [hpx]
      exact ((hE α (π p) hp _ (π k') ⟨k', hk', rfl⟩).trans
        (mul_le_mul_of_nonneg_left hha (zero_le_one.trans (hEα α)))).trans_eq
          (mul_assoc (Eα α) (C₀ * Real.exp (r * B₁)) (Real.exp (r * s))).symm
    let M := 𝓕.omitSimpleRoot α.val
    have hRf := j.representedRadicalLift_rational_invariant M (hfR q)
    have hCT := j.coverRelativeCuspidalConstantTerm hπ hσ P α.2 (f q)
      (hf q).1 (hfR q) (hfU q) (hCusp q)
    let M₀ := Wn * H ^ R * size q
    have hM₀ : 0 ≤ M₀ := mul_nonneg (mul_nonneg hWn (Real.rpow_nonneg hH.le _)) (hsize q)
    have hfdec := hiter α p hp a ha t ht k hk hx (f q) (hf q) hRf (hfL q) hCT M₀ hM₀
      (fun k' hk' _ w hw' => (hWord w hw' q _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (zero_le_one.trans (one_le_adelicHeight F G rho hN _)) (hHcap k' hk') hR) hWn) (hsize q)))
    have hExpo : relativeCharacterDecay rT α.val a ^ n * H ^ e ≤ Dα α ^ e := by
      rw [relativeCharacterDecay_pow_exp rT, show H = Dα α * Real.exp (r * s) by rfl,
        Real.mul_rpow (hDα α).le (Real.exp_pos _).le, ← Real.exp_mul]
      change Real.exp (-(n : ℝ) / D * s) * (Dα α ^ e * Real.exp (r * s * e)) ≤ _
      rw [mul_left_comm, ← Real.exp_add]
      have h : -(n : ℝ) / D * s + r * s * e ≤ 0 := by
        calc
          _ = (r * e - (n : ℝ) / D) * s := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn') hs₀
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr h)
        (Real.rpow_nonneg (hDα α).le _)).trans_eq (mul_one _)
    have hcoef : Tail α ≤ Base + ∑ β, Tail β :=
      (Finset.single_le_sum (f := Tail) (fun β _ => hTail β) (Finset.mem_univ α)).trans
        (le_add_of_nonneg_left hBase)
    calc
      ‖f q x‖ * heightE x ^ m ≤ (Cα α * relativeCharacterDecay rT α.val a ^ n * M₀) * H ^ m :=
        mul_le_mul hfdec (pow_le_pow_left₀ hxH.le (hHcap k (hKin α hk)) _) (pow_nonneg hxH.le _)
          (mul_nonneg (mul_nonneg (hCα α) (pow_nonneg (relativeCharacterDecay_pos rT α.val a).le _)) hM₀)
      _ = Cα α * Wn * size q * (relativeCharacterDecay rT α.val a ^ n * H ^ e) := by
        rw [show e = R + (m : ℝ) by rfl, Real.rpow_add hH, Real.rpow_natCast]
        dsimp only [M₀]
        ring
      _ ≤ Cα α * Wn * size q * Dα α ^ e :=
        mul_le_mul_of_nonneg_left hExpo (mul_nonneg (mul_nonneg (hCα α) hWn) (hsize q))
      _ = Tail α * size q := by dsimp only [Tail]; ring
      _ ≤ (Base + ∑ β, Tail β) * size q := mul_le_mul_of_nonneg_right hcoef (hsize q)

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts
