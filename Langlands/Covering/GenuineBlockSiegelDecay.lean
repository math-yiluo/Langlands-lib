import Langlands.Covering.GenuineArchimedeanCutTransport
import Langlands.Covering.GenuineArchimedeanLineDifferences
import Langlands.Covering.GenuineBlockAverageDifferences

/-! # Cut-average decay in block Siegel chambers -/

noncomputable section

set_option autoImplicit false

open Langlands.Automorphic Langlands.GeneralLinear Langlands.Global NumberField
  Multiplicative Set Filter Topology
open Langlands.Global.PrimitiveAdelicHeight
open scoped Pointwise Matrix.Norms.Operator

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type*} [Field K] [NumberField K] {r a b : ℕ}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

local notation "Mi" => Matrix (Fin a) (Fin b) (mixedEmbedding.mixedSpace K)
local notation "Ma" => Matrix (Fin a) (Fin b) (Adeles K)
local notation "coeff" => archimedeanGLCoordinates K r
local notation "mixed" => (fun g : E => coeff (AdelicGL.infinite K r (p g)))
local notation "height" => AdelicMatrixHeight.height K r

private def rightCutLine (U : UnipotentLiftFamily p s) (h : a + b = r)
    (Y : Mi) (g : E) : Multiplicative ℝ →ₜ* E where
  toFun t := g⁻¹ * cutArchimedeanLift U h (ofAdd (t.toAdd • Y)) * g
  map_one' := by simp
  map_mul' t s := by
    simp only [toAdd_mul, add_smul, ofAdd_add, map_mul]
    group
  continuous_toFun := (continuous_const.mul
    ((cutArchimedeanLift U h).continuous.comp
      (continuous_ofAdd.comp (continuous_toAdd.smul continuous_const)))).mul continuous_const

private theorem finite_rightCutLine (U : UnipotentLiftFamily p s) (h : a + b = r)
    (Y : Mi) (g : E) (t : Multiplicative ℝ) :
    AdelicGL.finite K r (p (rightCutLine U h Y g t)) = 1 := by
  change AdelicGL.finite K r (p (g⁻¹ * cutArchimedeanLift U h (ofAdd (t.toAdd • Y)) * g)) = 1
  simp

private theorem mixed_rightCutLine (U : UnipotentLiftFamily p s) (h : a + b = r)
    (Y : Mi) (g : E) (t : ℝ) :
    (mixed (rightCutLine U h Y g (ofAdd t))).val =
      1 + t • ((mixed g)⁻¹.val * cutDirection h Y * (mixed g).val) := by
  change (mixed (g⁻¹ * cutArchimedeanLift U h (ofAdd (t • Y)) * g)).val = _
  simp only [map_mul, map_inv, infinite_coordinates_projection_cutArchimedeanLift, Units.val_mul,
    blockUnipotent_val_eq_one_add_cutDirection, cutDirection_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [show (mixed g)⁻¹.val * (mixed g).val = 1 from (mixed g).inv_val]

private theorem index_val_succ (P : BlockShape r) (i : Fin P.length)
    (j k : Fin (P.size i)) (hjk : j.val + 1 = k.val) :
    (P.index i j).val + 1 = (P.index i k).val := by
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  omega

private theorem exists_cut_outside_radical (P : BlockShape r) (h : a + b = r)
    (i : Fin P.length) (j k : Fin (P.size i))
    (hj : (P.index i j).val + 1 = a) (hk : (P.index i k).val = a) :
    ∃ X : Ma, blockUnipotent h X ∉ P.unipotentSubgroup (Adeles K) := by
  let l : Fin a := ⟨(P.index i j).val, by omega⟩
  let m : Fin b := ⟨0, by have := (P.index i k).isLt; omega⟩
  refine ⟨Matrix.single l m 1, fun hmem => ?_⟩
  rw [P.mem_unipotentSubgroup_iff_sub_one_mem (Adeles K) (Adeles K),
    blockUnipotent_val_eq_one_add_cutDirection, add_sub_cancel_left, P.mem_upperBlocks] at hmem
  have hz := hmem ⟨i, j⟩ ⟨i, k⟩ (lt_irrefl i)
  change cutDirection h (Matrix.single l m (1 : Adeles K)) (P.index i j) (P.index i k) = 0 at hz
  have hl : blockEquiv h (.inl l) = P.index i j := Fin.ext (by simp [blockEquiv, l])
  have hm : blockEquiv h (.inr m) = P.index i k := Fin.ext (by
    simp [blockEquiv, finSumFinEquiv_apply_right, m, hk])
  rw [← hl, ← hm] at hz
  have : Nontrivial (Adeles K) := (AdeleRing.algebraMap_injective (𝓞 K) K).nontrivial
  simp [cutDirection, blockEquiv] at hz

variable [CompactSpace (AdeleQuotient K)]

set_option maxHeartbeats 900000 in
private theorem exists_norm_blockConstantTerm_le_of_adjacent (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (hr : 0 < r)
    (hp : Continuous p) (hopen : IsOpenMap p) (P : BlockShape r) (h : a + b = r)
    {φ : E → ℂ} (hgood : IsBorelGood s φ) (hlevel : HasFiniteLevel p φ)
    (hsmooth : IsArchimedeanSmooth p φ) (hgrowth : HasUniformModerateGrowth p φ)
    (hfix : ∀ X : Ma, p (U.lift h (ofAdd X)) ∈ P.unipotentSubgroup (Adeles K) →
      ∀ g, blockConstantTerm U P φ (U.lift h (ofAdd X) * g) = blockConstantTerm U P φ g)
    (hzero : blockUnipotentAverage (U.lift h) (blockConstantTerm U P φ) = 0)
    {L R : Set E} (hL : IsCompact L) (hR : IsCompact R)
    (hLt : ∀ l ∈ L, p l ∈ upperTriangularSubgroup r (Adeles K))
    {t B c : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (i : Fin P.length) (j k : Fin (P.size i))
    (hj : (P.index i j).val + 1 = a) (hk : (P.index i k).val = a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l ∈ L, ∀ e ∈ R, ∀ d : E, ∀ x : Fin r → ℝ,
      x ∈ blockSiegelChamber P t → (∀ f, |∑ j, x (P.index f j)| ≤ B) →
      p d = positiveDiagonal K r (ofAdd x) →
      x (P.index i j) - x (P.index i k) = blockAdjacentLogGap P x →
      ‖blockConstantTerm U P φ (l * d * e)‖ ≤ C * Real.exp (-(c * r) * blockAdjacentLogGap P x) := by
  classical
  let Φ := blockConstantTerm U P φ
  have hΦ : IsBorelGood s Φ := by
    change IsBorelGood s (blockConstantTerm U P φ)
    rw [blockConstantTerm_eq_stepFold]
    exact hgood.stepFold U hcent hm hker _ _
  obtain ⟨d₀, hdiff⟩ := exists_norm_lifted_archimedeanLine_difference_le hr hopen hsmooth hgrowth
  let deg : ℝ := Module.finrank ℚ K
  let rate := deg * r
  obtain ⟨N, hN⟩ := exists_nat_gt (rate * d₀ + c * r)
  obtain ⟨CD, hCD, hdiff⟩ := hdiff N
  obtain ⟨Cfold, hCfold, hfold⟩ := exists_compact_blockConstantTerm_difference_bound U hcent hm hker P
  let V := {X | ∀ l ∈ L, ∀ e ∈ R, ∀ d : E, AdelicGL.finite K r (p d) = 1 →
    ∀ q : ℕ, ∀ w : E,
      Φ (w * (cutFiniteLift U h (ofAdd X)) ^ q * (l * d * e)) = Φ (w * (l * d * e))}
  have hV : V ∈ 𝓝 0 :=
    eventually_cutFiniteLift_rightInvariant U h hcent hm hker (hlevel.blockConstantTerm U P) hL hR
  obtain ⟨Q, hQ, hQfin, hQrep⟩ := exists_compact_cut_representatives (K := K) (a := a) (b := b) hV
  let transport : E × Ma → Mi := fun z => archimedeanCutTransport (p := p) h z.1
    (cutArchimedeanPart (K := K) (a := a) (b := b) z.2)
  have hpart : Continuous (fun z : E × Ma => (z.1, cutArchimedeanPart (K := K) z.2)) :=
    continuous_fst.prodMk ((cutArchimedeanPart (K := K) (a := a) (b := b)).continuous.comp continuous_snd)
  have htransport : Continuous transport := by
    change Continuous ((fun z : E × Mi => archimedeanCutTransport (p := p) h z.1 z.2) ∘
      (fun z : E × Ma => (z.1, cutArchimedeanPart (K := K) (a := a) (b := b) z.2)))
    apply Continuous.comp _ hpart
    exact continuous_archimedeanCutTransport (p := p) hp h
  let Yset := transport '' (L ×ˢ Q)
  have hYset : IsCompact Yset := (hL.prod hQ).image htransport
  obtain ⟨CY, hCY⟩ := (hYset.image (continuous_norm : Continuous fun Y : Mi => ‖Y‖)).bddAbove
  let liftTime : ℝ × Mi → E := fun z => cutArchimedeanLift U h (ofAdd (z.1 • sameBlockCut P h z.2))
  let W := liftTime '' (Icc (0 : ℝ) (N : ℝ) ×ˢ Yset)
  have hW : IsCompact W := (isCompact_Icc.prod hYset).image
    ((cutArchimedeanLift U h).continuous.comp
      (continuous_ofAdd.comp (continuous_fst.smul ((continuous_sameBlockCut P h).comp continuous_snd))))
  obtain ⟨CH, hCH, hheight⟩ := exists_height_mul_positiveDiagonal_le K hr
    (((hCfold.mul hL).mul hW).image hp) (hR.image hp)
  have hmix : Continuous mixed :=
    (archimedeanGLCoordinates K r).continuous.comp ((AdelicGL.infinite K r).continuous.comp hp)
  let knorm : E → ℝ := fun e => ‖(mixed e)⁻¹.val‖ * ‖(mixed e).val‖
  obtain ⟨CK, hCK⟩ := (hR.image (f := knorm)
    ((Units.continuous_val.comp hmix.inv).norm.mul (Units.continuous_val.comp hmix).norm)).bddAbove
  let D0 := max 0 CK * (r * (max 0 CY * Real.exp (2 * r * t)))
  let H0 := CH * Real.exp (deg * (B + r * t))
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hH0 : 0 ≤ H0 := mul_nonneg (zero_le_one.trans hCH) (Real.exp_nonneg _)
  let C := CD * D0 ^ N * H0 ^ d₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun l hl e he d x hx hsum hd hxgap => ?_⟩
  let gap := blockAdjacentLogGap P x
  have hgap := blockAdjacentLogGap_nonneg P x
  have hdfin : AdelicGL.finite K r (p d) = 1 := hd ▸ finite_positiveDiagonal x
  have hnorm := norm_le_of_blockSiegelChamber P ht hB hx hsum
  have hφbound : ‖Φ (l * d * e)‖ ≤ CD * (D0 * Real.exp (-gap)) ^ N *
      (H0 * Real.exp (rate * gap)) ^ d₀ := by
    apply norm_le_of_blockUnipotentAverage_eq_zero_of_periodic_differences
      (U.continuous_lift h) hΦ.1 (hΦ.2.isRationallyPeriodic U h)
      (l * d * e) (by rw [hzero]; rfl) hQrep N
    intro X hX
    let Y := transport (l, X)
    let S := sameBlockCut P h Y
    have hY : Y ∈ Yset := mem_image_of_mem transport ⟨hl, hX⟩
    have hYbound (u : Fin a) (v : Fin b) : ‖Y u v‖ ≤ max 0 CY := by
      refine le_trans ?_ ((hCY (mem_image_of_mem (fun Y : Mi => ‖Y‖) hY)).trans (le_max_right ..))
      rw [Matrix.linfty_opNorm_def]
      change (↑‖Y u v‖₊ : ℝ) ≤ _
      apply NNReal.coe_le_coe.mpr
      calc
        ‖Y u v‖₊ ≤ ∑ j : Fin b, ‖Y u j‖₊ :=
          Finset.single_le_sum (f := fun j => ‖Y u j‖₊) (fun _ _ => zero_le) (Finset.mem_univ v)
        _ ≤ _ := Finset.le_sup (f := fun u => ∑ j : Fin b, ‖Y u j‖₊) (Finset.mem_univ u)
    let line := rightCutLine U h S (d * e)
    let Z := (mixed (d * e))⁻¹.val * cutDirection h S * (mixed (d * e)).val
    have hZ : ‖Z‖ ≤ D0 * Real.exp (-gap) := by
      let Z₀ := (mixed d)⁻¹.val * cutDirection h S * (mixed d).val
      have hZ₀ : ‖Z₀‖ ≤ r * (max 0 CY * (Real.exp (2 * r * t) * Real.exp (-gap))) := by
        simpa only [Z₀, hd, hxgap] using
          norm_positiveDiagonal_conj_sameBlockCut_le P ht hx h i j k hj hk Y
            (le_max_left 0 CY) hYbound
      have heq : Z = (mixed e)⁻¹.val * Z₀ * (mixed e).val := by
        dsimp only [Z, Z₀]
        simp only [map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
      have hK : knorm e ≤ max 0 CK :=
        (hCK (mem_image_of_mem knorm he)).trans (le_max_right ..)
      calc
        ‖Z‖ ≤ knorm e * ‖Z₀‖ := by
          rw [heq]
          calc
            _ ≤ (‖(mixed e)⁻¹.val‖ * ‖Z₀‖) * ‖(mixed e).val‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ = _ := by dsimp [knorm]; ring
        _ ≤ max 0 CK * (r * (max 0 CY * (Real.exp (2 * r * t) * Real.exp (-gap)))) :=
          mul_le_mul hK hZ₀ (norm_nonneg _) (le_max_left ..)
        _ = _ := by dsimp [D0]; ring
    have hsample (q : ℕ) :
        Φ (U.lift h (ofAdd (q • X)) * (l * d * e)) =
          Φ (l * (cutArchimedeanLift U h (ofAdd ((q : ℝ) • S)) * (d * e))) := by
      have hscale : sameBlockCut P h (archimedeanCutTransport (p := p) h l
          (q • cutArchimedeanPart (K := K) X)) = (q : ℝ) • S := by
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        apply Matrix.ext
        intro u v
        simp only [S, Y, transport, archimedeanCutTransport, Matrix.mul_smul, Matrix.smul_mul,
          sameBlockCut, Matrix.of_apply, Matrix.smul_apply]
        split_ifs <;> simp
      rw [← cutArchimedeanLift_mul_cutFiniteLift U h (q • X),
        map_nsmul (cutArchimedeanPart (K := K) (a := a) (b := b)) q X,
        map_nsmul (cutFinitePart (K := K) (a := a) (b := b)) q X,
        ofAdd_nsmul q (cutFinitePart X), map_pow, hQfin X hX l hl e he d hdfin q,
        mul_assoc l d e,
        apply_cutArchimedeanLift_mul_eq_sameBlockCut U hcent hm hker P h (φ := Φ) hfix l (hLt l hl),
        hscale]
    rw [iteratedTranslationDifference_congr (fun q _ => hsample q)]
    apply hfold φ hgood _ N
    intro w hw
    have horbit (τ : ℝ) :
        w * (l * (cutArchimedeanLift U h (ofAdd (τ • S)) * (d * e))) =
          (w * l * d * e) * line (ofAdd τ) := by
      change _ = (w * l * d * e) * ((d * e)⁻¹ * cutArchimedeanLift U h (ofAdd (τ • S)) * (d * e))
      group
    simp only [horbit]
    have hHbound (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (N : ℝ)) :
        height (p ((w * l * d * e) * line (ofAdd τ))) ≤ H0 * Real.exp (rate * gap) := by
      let v := cutArchimedeanLift U h (ofAdd (τ • S))
      have hv : v ∈ W := ⟨(τ, Y), ⟨hτ, hY⟩, rfl⟩
      rw [← horbit, show w * (l * (v * (d * e))) = (w * l * v) * d * e by
        simp only [mul_assoc], map_mul, map_mul, hd]
      calc
        _ ≤ CH * Real.exp (deg * ‖x‖) :=
          hheight _ (mem_image_of_mem p (Set.mul_mem_mul (Set.mul_mem_mul hw hl) hv))
            _ (mem_image_of_mem p he) x
        _ ≤ CH * Real.exp (deg * (B + r * (t + gap))) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _))) (zero_le_one.trans hCH)
        _ = _ := by
          dsimp only [H0, rate]
          rw [mul_assoc, ← Real.exp_add, show deg * (B + r * (t + gap)) =
            deg * (B + r * t) + deg * r * gap by ring]
    refine (hdiff line Z (finite_rightCutLine U h S _) (mixed_rightCutLine U h S _)
      (w * l * d * e) _ hHbound).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ N) hCD)
      (pow_nonneg (mul_nonneg hH0 (Real.exp_nonneg _)) _)
  calc
    ‖Φ (l * d * e)‖ ≤ _ := hφbound
    _ = C * Real.exp ((rate * d₀ - N) * gap) := by
      rw [show (rate * d₀ - N) * gap = (N : ℝ) * -gap + (d₀ : ℝ) * (rate * gap) by ring]
      simp only [C, mul_pow, Real.exp_add, Real.exp_nat_mul]
      ring
    _ ≤ C * Real.exp (-(c * r) * gap) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith : rate * d₀ - N ≤ -(c * r)) hgap)) hC

set_option maxHeartbeats 900000 in
/-- Assume positive rank, compact additive adelic quotient, and a proper open surjective
projection with central kernel of finite exponent. For a continuous input invariant under
the lifted rational Borel, with finite level, archimedean smoothness and uniform moderate
growth, suppose the block constant term is invariant under lifted cut elements projecting
into the block radical and has zero average along each nontrivial maximal cut with a lift
projecting outside the radical. Then its norm decays at every positive exponential rate
in the logarithmic diagonal on a block Siegel chamber with bounded block log sums,
uniformly over compact outer factors with the left factor upper triangular. -/
theorem exists_norm_blockConstantTerm_le_on_blockSiegel (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hker : ∀ x, p x = 1 → x ^ m = 1) (hr : 0 < r)
    (hp : IsProperMap p) (hsurj : Function.Surjective p) (hopen : IsOpenMap p)
    (P : BlockShape r) {φ : E → ℂ} (hgood : IsBorelGood s φ)
    (hlevel : HasFiniteLevel p φ) (hsmooth : IsArchimedeanSmooth p φ)
    (hgrowth : HasUniformModerateGrowth p φ)
    (hfix : ∀ {a b : ℕ} (h : a + b = r) (Y : AdelicBlockUnipotent K a b),
      p (U.lift h Y) ∈ P.unipotentSubgroup (Adeles K) →
      ∀ g, blockConstantTerm U P φ (U.lift h Y * g) = blockConstantTerm U P φ g)
    (hzero : ∀ {a b : ℕ} (h : a + b = r), 0 < a → 0 < b →
      (¬ ∀ Y : AdelicBlockUnipotent K a b, p (U.lift h Y) ∈ P.unipotentSubgroup (Adeles K)) →
      blockUnipotentAverage (U.lift h) (blockConstantTerm U P φ) = 0)
    (L R : Set (AdelicGL K r)) (t B c : ℝ) (hL : IsCompact L) (hR : IsCompact R)
    (hLt : L ⊆ (upperTriangularSubgroup r (Adeles K) : Set (AdelicGL K r)))
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ∀ l ∈ L, ∀ k ∈ R, ∀ x : Fin r → ℝ,
      x ∈ blockSiegelChamber P t → (∀ i, |∑ j, x (P.index i j)| ≤ B) →
      p g = l * positiveDiagonal K r (ofAdd x) * k →
      ‖blockConstantTerm U P φ g‖ ≤ C * Real.exp (-c * ‖x‖) := by
  classical
  let L' := p ⁻¹' L
  let R' := p ⁻¹' R
  have hL' : IsCompact L' := hp.isCompact_preimage hL
  have hR' : IsCompact R' := hp.isCompact_preimage hR
  let A := {q : Σ i : Fin P.length, Fin (P.size i) × Fin (P.size i) //
    q.2.1.val + 1 = q.2.2.val}
  have hpair (q : A) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ l ∈ L', ∀ e ∈ R', ∀ d : E, ∀ x : Fin r → ℝ,
        x ∈ blockSiegelChamber P t → (∀ i, |∑ j, x (P.index i j)| ≤ B) →
        p d = positiveDiagonal K r (ofAdd x) →
        x (P.index q.val.1 q.val.2.1) - x (P.index q.val.1 q.val.2.2) = blockAdjacentLogGap P x →
        ‖blockConstantTerm U P φ (l * d * e)‖ ≤
          C * Real.exp (-(c * r) * blockAdjacentLogGap P x) := by
    rcases q with ⟨⟨i, j, k⟩, hjk⟩
    let a := (P.index i k).val
    have ha_lt : a < r := (P.index i k).isLt
    have h : a + (r - a) = r := Nat.add_sub_of_le ha_lt.le
    have hj : (P.index i j).val + 1 = a := index_val_succ P i j k hjk
    obtain ⟨X, hX⟩ := exists_cut_outside_radical (K := K) P h i j k hj rfl
    have hnot (hall : ∀ Y, p (U.lift h Y) ∈ P.unipotentSubgroup (Adeles K)) : False := by
      apply hX
      simpa only [U.isUnipotentLift h X] using hall (ofAdd X)
    exact exists_norm_blockConstantTerm_le_of_adjacent U hcent hm hker hr hp.continuous hopen
      P h hgood hlevel hsmooth hgrowth (fun X => hfix h (ofAdd X))
      (hzero h (by omega) (by omega) hnot)
      hL' hR' (fun l hl => hLt hl) ht hB i j k hj rfl
  choose C hC hbound using hpair
  let D := p ⁻¹' ((fun x : Fin r → ℝ => positiveDiagonal K r (ofAdd x)) ''
    Metric.closedBall 0 (B + r * t))
  have hD : IsCompact D := hp.isCompact_preimage ((isCompact_closedBall _ _).image
    ((positiveDiagonal K r).continuous.comp continuous_ofAdd))
  have hΦ : Continuous (blockConstantTerm U P φ) := by
    rw [blockConstantTerm_eq_stepFold]
    exact (hgood.stepFold U hcent hm hker _ _).1
  obtain ⟨C₀, hC₀⟩ := ((hL'.mul hD).mul hR').exists_bound_of_continuousOn hΦ.continuousOn
  let Ctotal := max 0 C₀ + ∑ q, C q
  have htotal : 0 ≤ Ctotal :=
    add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun q _ => hC q)
  refine ⟨Ctotal * Real.exp (c * (B + r * t)), mul_nonneg htotal (Real.exp_nonneg _), ?_⟩
  intro g l hl k hk x hx hsum hg
  obtain ⟨l', hpl⟩ := hsurj l
  obtain ⟨e, hpe⟩ := hsurj k
  have hl' : l' ∈ L' := by
    change p l' ∈ L
    rwa [hpl]
  have he : e ∈ R' := by
    change p e ∈ R
    rwa [hpe]
  let d := l'⁻¹ * g * e⁻¹
  have hd : p d = positiveDiagonal K r (ofAdd x) := by
    simp only [d, map_mul, map_inv, hpl, hpe, hg]
    group
  have hprod : l' * d * e = g := by
    dsimp only [d]
    group
  let gap := blockAdjacentLogGap P x
  have hnorm := norm_le_of_blockSiegelChamber P ht hB hx hsum
  change ‖x‖ ≤ B + r * (t + gap) at hnorm
  have hgapBound : ‖blockConstantTerm U P φ g‖ ≤ Ctotal * Real.exp (-(c * r) * gap) := by
    by_cases hgap : 0 < gap
    · obtain ⟨i, j, k, hjk, hgapEq⟩ := exists_adjacent_eq_blockAdjacentLogGap P x hgap
      let q : A := ⟨⟨i, j, k⟩, hjk⟩
      have hq : C q ≤ Ctotal := (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ q)).trans
        (le_add_of_nonneg_left (le_max_left _ _))
      rw [← hprod]
      exact (hbound q l' hl' e he d x hx hsum hd hgapEq).trans
        (mul_le_mul_of_nonneg_right hq (Real.exp_nonneg _))
    · have hgapEq : gap = 0 := le_antisymm (le_of_not_gt hgap) (blockAdjacentLogGap_nonneg P x)
      have hball : x ∈ Metric.closedBall 0 (B + r * t) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa [hgapEq] using hnorm
      have hd' : d ∈ D := ⟨x, hball, hd.symm⟩
      rw [hgapEq, mul_zero, Real.exp_zero, mul_one, ← hprod]
      exact (hC₀ _ (Set.mul_mem_mul (Set.mul_mem_mul hl' hd') he)).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hC q)))
  calc
    _ ≤ Ctotal * Real.exp (-(c * r) * gap) := hgapBound
    _ ≤ Ctotal * Real.exp (c * (B + r * t) - c * ‖x‖) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) htotal
      have hscaled := mul_le_mul_of_nonneg_left hnorm hc.le
      change c * ‖x‖ ≤ c * (B + r * (t + gap)) at hscaled
      linarith only [hscaled]
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]

end Langlands.Covering.GenuineAutomorphic
