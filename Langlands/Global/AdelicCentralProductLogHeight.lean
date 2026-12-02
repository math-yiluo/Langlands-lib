import Langlands.Global.AdelicFullRationalQuotientProduct
import Langlands.Global.AdelicWeakConstantTermChamberExtrapolation
import Langlands.Global.AdelicNormOneSiegelDominatedIntegrability
import Langlands.Global.InducedInnerProductSesquilinearProof

/-! # Logarithmic height in central and norm-one quotient coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.PositiveRealTorus

open GroupScheme AdelicGroupPoints RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {N r : ℕ} (rho : MatrixRepresentation G (Fin N))
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  [(characterRestrict i).range.FiniteIndex]
  (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))

local notation "A" => intrinsicSubgroup F T
local notation "G₁" => normOneSubgroup F G
local notation "Q" => RationalQuotient F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "pt" => positivePointMap F G T i
local notation "logA" => positiveLogCoordinateEquiv F T (ULift (Fin r)) e
local notation "σ" => adelicLogHeight F G rho
local notation "σQ" => rationalLogHeight F G rho
local notation "H" => adelicHeight F G rho
local notation "S" => adelicSourceNorm F G rho
local notation "d" => (Module.finrank ℚ F : ℝ)
local notation "c" => ((N : ℝ) ^ (∑ v : InfinitePlace F, v.mult))

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem logHeight_compare (hN : 0 < N) (g : AdelicGroupPoints F G) :
    σ g ≤ 1 + Real.log (H g) ∧ Real.log (H g) ≤ Real.log c + σ g := by
  have hc : (1 : ℝ) ≤ c := one_le_pow₀ (by exact_mod_cast hN)
  have hS := adelicSourceNorm_pos F G rho hN g
  have hh : 1 ≤ H g := one_le_adelicHeight F G rho hN g
  have he : H g = c * S g := adelicHeight_eq_scalar_mul_sourceNorm F G rho g
  have hmax : max 1 (S g) ≤ H g :=
    max_le hh ((le_mul_of_one_le_left hS.le hc).trans_eq he.symm)
  have hp : 0 < max 1 (S g) := lt_max_of_lt_left one_pos
  refine ⟨?_, ?_⟩
  · change 1 + Real.log (max 1 (S g)) ≤ _
    linarith [Real.log_le_log hp hmax]
  · rw [he, Real.log_mul (zero_lt_one.trans_le hc).ne' hS.ne']
    have hl := Real.log_le_log hS (le_max_right (1 : ℝ) (S g))
    unfold adelicLogHeight
    linarith

set_option maxHeartbeats 1600000 in
omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem exists_logCoordNorm_le_adelicLogHeight (hN : 0 < N) (hrho : IsClosedSubgroup rho) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : A) (m : G₁),
      1 + ‖(logA a).toAdd‖ ≤ C * σ (pt a * m.val) := by
  obtain ⟨n, hn, hχ⟩ := exists_characterNorm_full F T i e
  choose χ hχ using hχ
  choose b₀ b₁ hb₀ hb₁ hb using fun j => exists_abs_characterLog_le rho hN hrho (χ j)
  have hc : 1 ≤ c := one_le_pow₀ (by exact_mod_cast hN)
  let b (j : ULift (Fin r)) := b₀ j + b₁ j * (1 + Real.log c)
  have hb' (j : ULift (Fin r)) : 0 ≤ b j :=
    add_nonneg (hb₀ j) (mul_nonneg (hb₁ j) (by linarith [Real.log_nonneg hc]))
  let B := ∑ j, b j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hb' j
  refine ⟨1 + B, le_add_of_nonneg_right hB, fun a m => ?_⟩
  let g := pt a * m.val
  have hσ := one_le_adelicLogHeight rho g
  have hl : Real.log (H g) ≤ (1 + Real.log c) * σ g := by
    have := (logHeight_compare rho hN g).2
    nlinarith [Real.log_nonneg hc]
  have ha : a.val ∈ subgroup F (ULift (Fin r)) T e := by
    rw [subgroup_eq_intrinsicSubgroup]
    exact a.property
  obtain ⟨x, hx⟩ := (mem_subgroup_iff F (ULift (Fin r)) T e a.val).mp ha
  have hLog (j : ULift (Fin r)) : characterLog F G g (χ j) = (n : ℝ) * (logA a).toAdd j := by
    have hNorm : characterNorm F G (χ j).toMul g = x j ^ (n * Module.finrank ℚ F) := by
      rw [show g = pt a * m.val from rfl, map_mul,
        (mem_normOneSubgroup F G m.val).mp m.property, mul_one, positivePointMap_apply, ← hx, hχ]
    rw [characterLog_apply, hNorm, Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow]
    change (↑(n * Module.finrank ℚ F) : ℝ) * Real.log (((x j : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      (n : ℝ) * characterLog F T.toGrp a.val (coordinateCharacter F (ULift (Fin r)) T e j)
    rw [← hx, characterLog_full_coordinateCharacter, Nat.cast_mul]
    ring
  have hxσ : ‖(logA a).toAdd‖ ≤ B * σ g := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (zero_le_one.trans hσ))).mpr
    intro j
    rw [Real.norm_eq_abs]
    have he := hb j g
    rw [hLog j, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at he
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc
      |(logA a).toAdd j| ≤ n * |(logA a).toAdd j| :=
        le_mul_of_one_le_left (abs_nonneg _) hn'
      _ ≤ b₀ j + b₁ j * Real.log (H g) := he
      _ ≤ b j * σ g := by
        dsimp only [b]
        nlinarith [hb₀ j, mul_nonneg (hb₁ j) (sub_nonneg.mpr hl)]
      _ ≤ B * σ g := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hb' k) (Finset.mem_univ j)) (zero_le_one.trans hσ)
  nlinarith

set_option maxHeartbeats 1500000 in
omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [(characterRestrict i).range.FiniteIndex] in
private theorem exists_adelicLogHeight_inverse_positive_le (hN : 0 < N) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : A, σ ((pt a)⁻¹) ≤ B * (1 + ‖(logA a).toAdd‖) := by
  obtain ⟨b, hb, k, hB⟩ := exists_adelicHeight_map_full_le F rho hN T i e
  let C := max 1 b
  have hC : 1 ≤ C := le_max_left _ _
  have hd := degree_pos F
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := F)))
  refine ⟨1 + Real.log C + ↑(k * r), by linarith [Real.log_nonneg hC, Nat.cast_nonneg (α := ℝ) (k * r)], fun a => ?_⟩
  have ha : a.val ∈ subgroup F (ULift (Fin r)) T e := by
    rw [subgroup_eq_intrinsicSubgroup]
    exact a.property
  obtain ⟨x, hx⟩ := (mem_subgroup_iff F (ULift (Fin r)) T e a.val).mp ha
  let s (j : ULift (Fin r)) : ℝ := max (((x j : ℝ≥0ˣ) : ℝ≥0) : ℝ)
    ((((x j)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  have hs (j : ULift (Fin r)) : 1 ≤ s j := by
    dsimp only [s]
    exact_mod_cast one_le_max_inv (x j)
  have hLog (j : ULift (Fin r)) : Real.log (s j) ≤ ‖(logA a).toAdd‖ := by
    have he : (logA a).toAdd j = d * Real.log (((x j : ℝ≥0ˣ) : ℝ≥0) : ℝ) := by
      change characterLog F T.toGrp a.val (coordinateCharacter F (ULift (Fin r)) T e j) = _
      rw [← hx, characterLog_full_coordinateCharacter]
    have hbnd := norm_le_pi_norm (f := (logA a).toAdd) j
    rw [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg hd.le] at hbnd
    have hAbs : |Real.log (((x j : ℝ≥0ˣ) : ℝ≥0) : ℝ)| ≤ ‖(logA a).toAdd‖ :=
      (le_mul_of_one_le_left (abs_nonneg _) hd₁).trans hbnd
    rcases max_choice (((x j : ℝ≥0ˣ) : ℝ≥0) : ℝ) ((((x j)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) with h | h
    · change Real.log (max _ _) ≤ _
      rw [h]
      exact (le_abs_self _).trans hAbs
    · change Real.log (max _ _) ≤ _
      rw [h, Units.val_inv_eq_inv_val, NNReal.coe_inv, Real.log_inv]
      exact (neg_le_abs _).trans hAbs
  have hSize : ((positiveSize x : ℝ≥0) : ℝ) = ∏ j, s j := by
    simp only [positiveSize, NNReal.coe_prod, NNReal.coe_max, s]
  have hSizePos : 0 < ((positiveSize x : ℝ≥0) : ℝ) := by
    rw [hSize]
    exact Finset.prod_pos fun j _ => zero_lt_one.trans_le (hs j)
  have hLogSize : Real.log ((positiveSize x : ℝ≥0) : ℝ) ≤ r * ‖(logA a).toAdd‖ := by
    rw [hSize, Real.log_prod (fun j _ => (zero_lt_one.trans_le (hs j)).ne')]
    exact (Finset.sum_le_sum (fun j _ => hLog j)).trans_eq (by simp)
  have hHeight : H (pt a) ≤ C * ((positiveSize x : ℝ≥0) : ℝ) ^ k := by
    rw [positivePointMap_apply, ← hx]
    exact (hB x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hSizePos.le _))
  have hLogHeight := Real.log_le_log (zero_lt_one.trans_le (one_le_adelicHeight F G rho hN (pt a))) hHeight
  rw [Real.log_mul (zero_lt_one.trans_le hC).ne' (pow_pos hSizePos _).ne', Real.log_pow] at hLogHeight
  obtain ⟨hh, _⟩ := logHeight_compare rho hN ((pt a)⁻¹)
  rw [adelicHeight_inv] at hh
  rw [Nat.cast_mul]
  have hh' := mul_le_mul_of_nonneg_left hLogSize (Nat.cast_nonneg (α := ℝ) k)
  have hpos := mul_nonneg (Real.log_nonneg hC) (norm_nonneg (logA a).toAdd)
  nlinarith [norm_nonneg (logA a).toAdd, mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
    (Nat.cast_nonneg (α := ℝ) r)]

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem le_const_mul_rationalLogHeight {C B : ℝ} (hC : 0 < C) (q : Q)
    (h : ∀ p : Γ, B ≤ C * σ (p.val * q.out)) : B ≤ C * σQ q := by
  let x := Real.exp (B / C - 1)
  have hx : 0 < x := Real.exp_pos _
  have ha (p : Γ) : x ≤ max 1 (S (p.val * q.out)) := by
    dsimp only [x]
    have hp : 0 < max 1 (S (p.val * q.out)) := zero_lt_one.trans_le (le_max_left _ _)
    rw [← Real.exp_log hp]
    apply Real.exp_le_exp.mpr
    have hdiv := (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using h p)
    dsimp only [adelicLogHeight] at hdiv
    linarith
  let z := ⨅ p : Γ, S (p.val * q.out)
  have hmax : x ≤ max 1 z := by
    by_cases h₁ : x ≤ 1
    · exact h₁.trans (le_max_left _ _)
    · exact (le_ciInf fun p => (le_max_iff.mp (ha p)).resolve_left h₁).trans (le_max_right _ _)
  have hl := Real.log_le_log hx hmax
  rw [Real.log_exp] at hl
  rw [mul_comm C]
  apply (div_le_iff₀ hC).mp
  unfold rationalLogHeight
  nlinarith

variable (hi : Function.Injective (characterRestrict i)) (hc : IsCentral i)

local notation "cmp" => rationalQuotientDecomposition F G T i hi (ULift (Fin r)) e hc

/-- On a positive-centre and norm-one coordinate chart, the full quotient logarithmic height
simultaneously controls the central coordinate norm and the norm-one quotient height. -/
def CentralProductLogHeightStatement : Prop :=
  have := ‹IsAffineHom G.X.hom›;
  have := ‹LocallyOfFiniteType G.X.hom›;
  0 < N → IsClosedSubgroup rho → ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : A) (q : Q₁),
    1 + ‖(logA a).toAdd‖ ≤ C * σQ (cmp (a, q)) ∧
      σQ (normOneQuotientInclusion F G q) ≤ C * σQ (cmp (a, q))

set_option maxHeartbeats 3600000 in
theorem centralProductLogHeight : CentralProductLogHeightStatement rho T i e hi hc := by
  intro hN hrho
  obtain ⟨C, hC, hcoord⟩ := exists_logCoordNorm_le_adelicLogHeight rho T i e hN hrho
  obtain ⟨B, hB, hcentre⟩ := exists_adelicLogHeight_inverse_positive_le rho T i e hN
  obtain ⟨D, hD, hmul⟩ := exists_adelicLogHeight_mul_le_add rho
  let E := 1 + B * C + D
  have hE : 1 ≤ E := by dsimp only [E]; nlinarith
  let L := max C E
  have hL : 1 ≤ L := hC.trans (le_max_left _ _)
  refine ⟨L, hL, fun a q => ?_⟩
  let m := (q.out : G₁)
  have hq : cmp (a, q) = LeftCosetSpace.mk Γ (pt a * m.val) := by
    rw [← show LeftCosetSpace.mk (rationalNormOneSubgroup F G) m = q from Quotient.out_eq q]
    exact rationalQuotientDecomposition_mk F G T i hi (ULift (Fin r)) e hc a m
  obtain ⟨p, hp, hout⟩ := InducedInnerProductSesquilinear.out_mk_eq_mul Γ (pt a * m.val)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hbounds (u : Γ) :
      1 + ‖(logA a).toAdd‖ ≤ L * σ (u.val * (cmp (a, q)).out) ∧
      σQ (normOneQuotientInclusion F G q) ≤ L * σ (u.val * (cmp (a, q)).out) := by
    let v : Γ := ⟨u.val * p, (Γ).mul_mem u.property hp⟩
    let m₀ : G₁ := ⟨v.val * m.val, (G₁).mul_mem (rationalSubgroup_le_normOneSubgroup F G v.property) m.property⟩
    have he : u.val * (cmp (a, q)).out = pt a * m₀.val := by
      rw [hq, hout, ← mul_assoc, ← mul_assoc, (positivePointMap_commute F G T i hc a v.val).symm.eq,
        mul_assoc]
    have hs := one_le_adelicLogHeight rho (pt a * m₀.val)
    rw [he]
    refine ⟨(hcoord a m₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hs)), ?_⟩
    have hNQ : normOneQuotientInclusion F G q = LeftCosetSpace.mk Γ m₀.val := by
      rw [← show LeftCosetSpace.mk (rationalNormOneSubgroup F G) m = q from Quotient.out_eq q,
        normOneQuotientInclusion_mk]
      exact (LeftCosetSpace.mk_subgroup_mul Γ v m.val).symm
    have hnq := rationalLogHeight_mk_le rho m₀.val
    have hmul' := hmul ((pt a)⁻¹) (pt a * m₀.val)
    rw [inv_mul_cancel_left] at hmul'
    rw [hNQ]
    refine hnq.trans (hmul'.trans ?_)
    refine (show σ ((pt a)⁻¹) + σ (pt a * m₀.val) + D ≤ E * σ (pt a * m₀.val) from ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hs))
    dsimp only [E]
    nlinarith [hcentre a, mul_le_mul_of_nonneg_left (hcoord a m₀) (zero_le_one.trans hB)]
  exact ⟨le_const_mul_rationalLogHeight rho hL' _ (fun u => (hbounds u).1),
    le_const_mul_rationalLogHeight rho hL' _ (fun u => (hbounds u).2)⟩

end Langlands.Global.PositiveRealTorus
