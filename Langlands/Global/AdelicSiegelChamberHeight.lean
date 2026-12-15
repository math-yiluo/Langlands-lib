import Langlands.Global.AdelicSiegelSplitRays
import Langlands.Global.AdelicSiegelRayDecay
import Langlands.Global.AdelicSiegelPointTorusFactor
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction
import Langlands.Analysis.PositiveChamberDescent

/-! # Logarithmic heights and lifted points in a shifted Siegel chamber -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

namespace Langlands.Global.StandardParabolicFamily
open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus RepresentationGrowth
  Langlands.Analysis

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)

local notation "Torus" => intrinsicSubgroup F T₀
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "rootLog" => (fun (a : Torus) (β : characterLattice fam.T) =>
  characterLog F T₀.toGrp a.val (j ≫ β))
local notation "u" => (fun (α : Δ) (a : Torus) => rootLog a α.val / 2)
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "A" => AdelicGroupPoints F G

/-- A simple-root logarithm viewed as a homomorphism into the additive reals. -/
def simpleLogHom (β : Δ) : Torus →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (rootLog x β.val)
  map_one' := by
    change characterLog F T₀.toGrp 1 (j ≫ β.val) = 0
    rw [characterLog_one]
    rfl
  map_mul' x y := by
    change characterLog F T₀.toGrp (x.val * y.val) (j ≫ β.val) = rootLog x β.val + rootLog y β.val
    rw [characterLog_mul]
    rfl

/-- Fundamental rays can be taken with arbitrarily large diagonal coordinate,
still arising from the split component of the corresponding maximal parabolic. -/
theorem exists_long_siegelFundamentalRays (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j)
    (R : ℝ) :
    ∃ r : Δ → Torus, (∀ α : Δ, R ≤ rootLog (r α) α.val) ∧
      (∀ α β : Δ, β ≠ α → rootLog (r α) β.val = 0) ∧
      (∀ (α : Δ) (n : ℕ), r α ^ n ∈ chamber 1) ∧
      ∀ (J : StandardIndex F G fam.i fam.ν) (α : Δ), α.val ∉ J.val →
        ∃ a : fam.positiveSplitComponent J, map F (fam.P J) G (fam.p J) a.val = aG (r α) := by
  obtain ⟨r,hoff,hpos,hch,hcomp⟩ := fam.exists_siegelFundamentalRays j hsetup
  choose m hm using fun α => exists_nat_gt (R / rootLog (r α) α.val)
  have hp (α β : Δ) : rootLog (r α ^ m α) β.val = (m α : ℝ) * rootLog (r α) β.val := by
    change (fam.simpleLogHom j β (r α ^ m α)).toAdd = _
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
    rfl
  refine ⟨fun α => r α ^ m α,fun α => ?_,fun α β hne => ?_,fun α n => ?_,fun J α hα => ?_⟩
  · rw [hp]
    exact ((div_lt_iff₀ (hpos α)).mp (hm α)).le
  · rw [hp]
    exact mul_eq_zero_of_right _ (hoff α β hne)
  · rw [← pow_mul]
    exact hch α _
  · obtain ⟨b,hb⟩ := hcomp J α hα
    exact ⟨b ^ m α,by rw [Subgroup.coe_pow,map_pow,hb,map_pow]⟩

variable [Fintype (simpleRelativeRoots fam.i fam.ν)] {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    {E : Type*} [Group E] (π : E →* AdelicGroupPoints F G)
local notation "X" => chamberPoints u (aG).toMonoidHom π
local notation "hgt" => (fun a : Torus => ∑ α : Δ, u α a)

/-- A fixed torus shift moves the whole weak chamber to the nonnegative
orthant. Its inverse is absorbed in a compact right factor. -/
theorem exists_chamberPoints_of_siegelPoint
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hrho : IsClosedSubgroup rho)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    (t : ℝ≥0ˣ) {Ω : Set A} (hΩ : IsCompact Ω) :
    ∃ (s : Torus) (W : Set A), IsCompact W ∧ ∀ (a : Torus) (x : E),
      IsSiegelPoint F G fam.T fam.i fam.ν T₀ j C t Ω a (π x) → π x ∈ normOneSubgroup F G →
      (s * a, x) ∈ X W := by
  classical
  obtain ⟨r,hr,hoff,_,_⟩ := fam.exists_long_siegelFundamentalRays j hsetup (-Real.log ((t : ℝ≥0) : ℝ))
  let s := ∏ α, r α
  obtain ⟨Y,hY,hmem⟩ := exists_isCompact_siegelPoint_eq_mul fam.connectedReductive hsetup rho hrho C t hΩ
  refine ⟨s,{(aG s)⁻¹} * Y,isCompact_singleton.mul hY, fun a x hx h1 => ?_⟩
  obtain ⟨y,hy,he⟩ := hmem a _ hx h1
  obtain ⟨_,_,_,_,_,_,ha,_⟩ := hx
  refine ⟨fun β => ?_,_,Set.mul_mem_mul (Set.mem_singleton _) hy,?_⟩
  · have hs : rootLog s β.val = rootLog (r β) β.val := by
      change (fam.simpleLogHom j β (∏ α, r α)).toAdd = _
      rw [map_prod,toAdd_prod,Finset.sum_eq_single_of_mem β (Finset.mem_univ _)]
      · rfl
      · intro α _ hne
        exact hoff α β (Ne.symm hne)
    have hmul : rootLog (s * a) β.val = rootLog s β.val + rootLog a β.val := by
      simp only [Subgroup.coe_mul,characterLog_mul]
      rfl
    have hlow : Real.log ((t : ℝ≥0) : ℝ) ≤ rootLog a β.val :=
      (mem_weakSimpleRootChamber_iff_log F T₀ fam.T j G fam.i fam.ν t a).mp ha _ β.property
    apply div_nonneg _ (by norm_num)
    rw [hmul,hs]
    linarith [hr β]
  · change π x = aG (s * a) * ((aG s)⁻¹ * y)
    rw [he,mul_comm s a,map_mul,mul_assoc,mul_inv_cancel_left]

/-- On a chamber with nonnegative coordinates, the half-log sum controls
the logarithmic height on the torus. -/
theorem exists_logHeight_le_chamberSum
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ a : Torus, (∀ α, 0 ≤ u α a) →
      1 + Real.log (adelicHeight F G rho (aG a)) ≤ V * (1 + hgt a) := by
  obtain ⟨V,hV,hbound⟩ := fam.exists_logHeight_le_of_simpleRoot_bounds j rho hsetup hN 1
  refine ⟨2 * V,by positivity,fun a ha => ?_⟩
  have hh : 0 ≤ hgt a := Finset.sum_nonneg fun α _ => ha α
  have hch : a ∈ chamber 1 := by
    apply (mem_weakSimpleRootChamber_iff_log F T₀ fam.T j G fam.i fam.ν 1 a).mpr
    intro β hβ
    have h : 0 ≤ rootLog a β / 2 := ha ⟨β,hβ⟩
    simp only [Units.val_one,NNReal.coe_one,Real.log_one]
    change 0 ≤ rootLog a β
    linarith
  have hval (β : characterLattice fam.T) (hβ : β ∈ Δ) : rootLog a β ≤ 2 * hgt a := by
    let betaRoot : Δ := ⟨β,hβ⟩
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun α : Δ => u α a)
      (fun α _ => ha α) (Finset.mem_univ betaRoot)
    rw [mul_comm (2 : ℝ)]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp h
  refine (hbound a hch (2 * hgt a) (by positivity) hval).trans ?_
  linarith

/-- A bounded chamber sum restricts all lifts to a compact set when the
projection is proper. -/
theorem exists_compact_chamberSum [TopologicalSpace E] (hp : IsProperMap π)
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) {W : Set A} (hW : IsCompact W) (R : ℝ) :
    ∃ K : Set E, IsCompact K ∧ ∀ x : X W, hgt x.val.1 ≤ R → x.val.2 ∈ K := by
  obtain ⟨V,hV,hbound⟩ := fam.exists_logHeight_le_chamberSum j rho hsetup hN
  let B := Real.exp (V * (1 + R))
  refine ⟨_, hp.isCompact_preimage ((isCompact_adelicHeightSublevel F G rho hN hrho B).mul hW),
    fun x hx => ?_⟩
  obtain ⟨w,hw,he⟩ := x.property.2
  refine ⟨aG x.val.1,?_,w,hw,he.symm⟩
  change adelicHeight F G rho (aG x.val.1) ≤ Real.exp (V * (1 + R))
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_adelicHeight F G rho hN _))).mp
  linarith [hbound x.val.1 x.property.1,mul_le_mul_of_nonneg_left hx hV]

/-- The logarithmic height of the actual projected point is controlled by
the same chamber sum, uniformly in the compact right factor. -/
theorem exists_adelicLogHeight_le_chamberSum
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) {W : Set A} (hW : IsCompact W) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : X W,
      adelicLogHeight F G rho (π x.val.2) ≤ L * (1 + hgt x.val.1) := by
  obtain ⟨V,hV,hbound⟩ := fam.exists_logHeight_le_chamberSum j rho hsetup hN
  obtain ⟨M,hM,hmul⟩ := exists_adelicLogHeight_mul_le rho hrho hW
  have hM0 := zero_le_one.trans hM
  refine ⟨M * V,mul_nonneg hM0 hV,fun x => ?_⟩
  obtain ⟨w,hw,he⟩ := x.property.2
  rw [he,mul_assoc M V]
  refine (hmul _ w hw).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (hbound _ x.property.1)) hM0)
  unfold adelicLogHeight
  apply add_le_add_right
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  refine max_le (one_le_adelicHeight F G rho hN _) ?_
  rw [adelicHeight_eq_scalar_mul_sourceNorm]
  exact le_mul_of_one_le_left (adelicSourceNorm_pos F G rho hN _).le
    (one_le_pow₀ (by exact_mod_cast hN : (1 : ℝ) ≤ N))

/-- Transfer a bound on the positive orthant to a bound on norm-one Siegel
points. The hypothesis may use boundedness of the function on bounded parts
of each chamber. -/
theorem siegel_bound_of_chamberSum [TopologicalSpace E] (hp : IsProperMap π)
    (hsetup : IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j) (hN : 0 < N)
    (hrho : IsClosedSubgroup rho) (f : E → ℂ) (hf : Continuous f)
    (h : ∀ W : Set A, IsCompact W →
      (∀ R : ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X W, hgt x.val.1 ≤ R → ‖f x.val.2‖ ≤ B) →
      ∀ d : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X W,
        ‖f x.val.2‖ * (1 + hgt x.val.1) ^ d ≤ B * Real.sqrt (δ x.val.1))
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    (t : ℝ≥0ˣ) {Ω : Set A} (hΩ : IsCompact Ω) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Torus) (x : E),
      IsSiegelPoint F G fam.T fam.i fam.ν T₀ j C t Ω a (π x) → π x ∈ normOneSubgroup F G →
      ‖f x‖ * adelicLogHeight F G rho (π x) ^ d ≤ B * Real.sqrt (δ a) := by
  obtain ⟨s,W,hW,hmem⟩ := fam.exists_chamberPoints_of_siegelPoint j rho π hsetup hrho C t hΩ
  obtain ⟨L,hL,hlog⟩ := fam.exists_adelicLogHeight_le_chamberSum j rho π hsetup hN hrho hW
  have hbase (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : X W, hgt x.val.1 ≤ R → ‖f x.val.2‖ ≤ B := by
    obtain ⟨K,hK,hsub⟩ := fam.exists_compact_chamberSum j rho π hp hsetup hN hrho hW R
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max 0 B,le_max_left _ _,fun x hx => (hB _ (hsub x hx)).trans (le_max_right _ _)⟩
  obtain ⟨B,hB,hbound⟩ := h W hW hbase d
  refine ⟨L ^ d * B * Real.sqrt (δ s),by positivity,fun a x hx hx1 => ?_⟩
  let y : X W := ⟨(s * a,x),hmem a x hx hx1⟩
  have hs : 0 ≤ adelicLogHeight F G rho (π x) := zero_le_one.trans (one_le_adelicLogHeight rho _)
  calc
    _ ≤ ‖f x‖ * (L * (1 + hgt y.val.1)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (hlog y) d) (norm_nonneg _)
    _ = L ^ d * (‖f x‖ * (1 + hgt y.val.1) ^ d) := by rw [mul_pow,mul_left_comm]
    _ ≤ L ^ d * (B * Real.sqrt (δ (s * a))) := mul_le_mul_of_nonneg_left (hbound y) (by positivity)
    _ = _ := by rw [fam.siegelModulus_sqrt_mul j hsetup]; simp only [mul_assoc]

end Langlands.Global.StandardParabolicFamily
