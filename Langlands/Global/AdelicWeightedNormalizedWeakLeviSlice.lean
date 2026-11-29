import Langlands.Global.AdelicWeakConstantTermLeviEstimates
import Langlands.Global.AdelicNormOneLeviSliceIntegrability
import Langlands.Global.AdelicCentralProductLogSquareIntegrability
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicSplitComponentShifts
import Langlands.Analysis.FiniteSubspaceInterpolation

/-! # Weighted square integrability of normalized weak Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global

private theorem exists_polynomialFunction_norm_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d : ℕ} {p : X → ℂ}
    (hp : p ∈ polynomialFunctions X d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖p x‖ ≤ B * (1 + ‖x‖) ^ d := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, hn, l, rfl⟩ := hp
    let L (i : Fin n) := (l i).toContinuousLinearMap
    refine ⟨∏ i, ‖L i‖, Finset.prod_nonneg (fun _ _ => norm_nonneg _), fun x => ?_⟩
    calc
      ‖∏ i, (l i x : ℂ)‖ = ∏ i, ‖L i x‖ := by
        rw [norm_prod]
        exact Finset.prod_congr rfl fun i _ => Complex.norm_real _
      _ ≤ ∏ i, (‖L i‖ * (1 + ‖x‖)) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        exact fun i _ => (L i).le_opNorm x |>.trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
      _ = (∏ i, ‖L i‖) * (1 + ‖x‖) ^ n := by rw [Finset.prod_mul_distrib]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hn)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  | zero => exact ⟨0, le_rfl, fun x => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨B, hB, hBp⟩ := hp
    obtain ⟨C, hC, hCq⟩ := hq
    refine ⟨B + C, add_nonneg hB hC, fun x => ?_⟩
    exact (norm_add_le (p x) (q x)).trans ((add_le_add (hBp x) (hCq x)).trans_eq (add_mul _ _ _).symm)
  | smul c p _ hp =>
    obtain ⟨B, hB, hBp⟩ := hp
    refine ⟨‖c‖ * B, mul_nonneg (norm_nonneg _) hB, fun x => ?_⟩
    change ‖c * p x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBp x) (norm_nonneg c)

private theorem continuous_of_mem_polynomialFunctions {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d : ℕ} {p : X → ℂ}
    (hp : p ∈ polynomialFunctions X d) : Continuous p := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨n, _, l, rfl⟩ := h
    exact continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp (l j).continuous_of_finiteDimensional
  | zero => exact continuous_const
  | add p q _ _ hp hq => exact hp.add hq
  | smul c p _ hp => exact continuous_const.mul hp

private theorem exists_modulatedPolynomial_interpolation {X I : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Fintype I]
    (d : I → ℕ) (phase : I → X → ℂ) (hPhase : ∀ i x, ‖phase i x‖ = 1)
    (hCPhase : ∀ i, Continuous (phase i)) :
    ∃ (s : ℕ) (nodes : Fin s → X) (weights : Fin s → X → ℂ) (B : ℝ) (D : ℕ),
      0 ≤ B ∧ (∀ j, Continuous (weights j)) ∧
      (∀ j x, ‖weights j x‖ ≤ B * (1 + ‖x‖) ^ D) ∧
      ∀ f : X → ℂ, f ∈ ⨆ i, (polynomialFunctions X (d i)).map (LinearMap.mulLeft ℂ (phase i)) →
        ∀ x, f x = ∑ j, weights j x * f (nodes j) := by
  classical
  let W (i : I) := (polynomialFunctions X (d i)).map (LinearMap.mulLeft ℂ (phase i))
  let (i : I) : FiniteDimensional ℂ (polynomialFunctions X (d i)) :=
    finiteDimensional_polynomialFunctions (d i)
  let (i : I) : FiniteDimensional ℂ (W i) :=
    inferInstanceAs (FiniteDimensional ℂ ((polynomialFunctions X (d i)).map (LinearMap.mulLeft ℂ (phase i))))
  obtain ⟨s, nodes, weights, hweights, hEval⟩ := Analysis.finiteSubspaceInterpolation X I W
  have hB (i : I) (j : Fin s) : Continuous (weights i j) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖weights i j x‖ ≤ B * (1 + ‖x‖) ^ d i := by
    obtain ⟨p, hp, he⟩ := hweights i j
    rw [← he]
    refine ⟨(hCPhase i).mul (continuous_of_mem_polynomialFunctions hp), ?_⟩
    obtain ⟨B, hB, hBp⟩ := exists_polynomialFunction_norm_le hp
    refine ⟨B, hB, fun x => ?_⟩
    change ‖phase i x * p x‖ ≤ _
    rw [norm_mul, hPhase, one_mul]
    exact hBp x
  choose B hBnonneg hBound using fun i j => (hB i j).2
  let D := Finset.univ.sup d
  let b (j : Fin s) := ∑ i, B i j
  let C := ∑ j, b j
  have hb (j : Fin s) : 0 ≤ b j := Finset.sum_nonneg fun i _ => hBnonneg i j
  refine ⟨s, nodes, fun j x => ∑ i, weights i j x, C, D, Finset.sum_nonneg (fun j _ => hb j),
    fun j => continuous_finsetSum _ (fun i _ => (hB i j).1), ?_, ?_⟩
  · intro j x
    calc
      _ ≤ ∑ i, ‖weights i j x‖ := norm_sum_le _ _
      _ ≤ ∑ i, B i j * (1 + ‖x‖) ^ D := Finset.sum_le_sum fun i _ =>
        (hBound i j x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x))
            (Finset.le_sup (f := d) (Finset.mem_univ i))) (hBnonneg i j))
      _ = b j * (1 + ‖x‖) ^ D := (Finset.sum_mul ..).symm
      _ ≤ C * (1 + ‖x‖) ^ D := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j)) (by positivity)
  · intro f hf x
    rw [hEval f hf x, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm

namespace StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions PositiveRealTorus
open InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "M" => fam.M Q
local notation "P" => fam.P Q
local notation "T" => fam.A Q
local notation "i" => fam.a Q
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "Z" => intrinsicSubgroup F T
local notation "Q₁" => NormOneRationalQuotient F M
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F M
local notation "rhoM" => rho.restrict (fam.l Q ≫ fam.p Q)
local notation "σ" => rationalLogHeight F M rhoM
local notation "ν" => normOneRationalQuotientHaarMeasure F M
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "pt" => positivePointMap F M T i
local notation "l" => map F M P (fam.l Q)
local notation "inc" => map F M G (fam.l Q ≫ fam.p Q)
local notation "p" => map F P G (fam.p Q)
local notation "cPt" => map F (T).toGrp P (i ≫ fam.l Q)
local notation "split[" x "]" => fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
local notation "qrep[" q "]" => ((q).out : normOneSubgroup F M).val
local notation "height[" q "]" => σ (normOneQuotientInclusion F M q)

local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

private theorem centralPoint_mem (a : Z) : cPt a.val ∈ fam.positiveSplitComponent Q :=
  ⟨a.val, a.property, rfl⟩

private theorem levi_centralPoint (a : Z) : l (pt a) = cPt a.val := by
  exact (map_comp_apply_of_hom i a.val).symm

set_option maxHeartbeats 1600000 in
private theorem normalizedRelativeLeviSlice_central (x : fam.relativeSimpleRoots Q → ℝ)
    (k : K) (f : A → ℂ) (a : Z) (m : B) :
    fam.normalizedRelativeLeviSlice x k f (pt a * m) =
      (fam.halfModulus Q (split[x] * l m))⁻¹ *
        fam.normalizedAction Q (cPt a.val) f (fam.relativeSplitAdelicPoint Q x * inc m * k.val) := by
  let t := cPt a.val
  have hinc : inc (pt a) = p t := by rw [map_comp_apply_of_hom, fam.levi_centralPoint Q]
  have hc : Commute (fam.relativeSplitAdelicPoint Q x) (inc (pt a)) :=
    (positivePointMap_commute F M T i (fam.isCompatible Q).splitComponent.1.2
      ((fam.relativeSplitCoordinatesEquiv Q).symm x).val (pt a)).map inc
  unfold normalizedRelativeLeviSlice normalizedAction
  rw [parameterPower_neg, map_mul l, fam.levi_centralPoint Q, map_mul inc,
    ← mul_assoc (fam.relativeSplitAdelicPoint Q x) _ (inc m), hc.eq, hinc]
  unfold halfModulus
  simp only [parameterPower_mul, mul_inv_rev]
  rw [← mul_assoc (p t) _ _, mul_assoc (p t) _ (inc m), mul_assoc (p t) _ k.val]
  ring

set_option maxHeartbeats 2600000 in
/-- At each extra positive translate and compact point a normalized weak slice has weighted norm-one square integrability. -/
theorem memLp_normalizedRelativeWeakLeviSlice_centralPoint
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (hWeak : WeakConstantTermLeviTemperedStatement) (hMax : IsMaximalCompactSubgroup F G K)
    (hrho : IsClosedSubgroup rho) {Φ ψ : A → ℂ}
    (hΦ : IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ)
    (hψ : fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ψ)
    (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (a : Z) :
    ∃ n : ℕ, MemLp (fun q : Q₁ =>
      fam.normalizedRelativeLeviSlice x k ψ (pt a * qrep[q]) / (height[q] : ℂ) ^ n) 2 ν := by
  let u := split[x] * cPt a.val
  have hu : u ∈ fam.positiveSplitComponent Q :=
    Subgroup.mul_mem _ (fam.relativeParabolicSplitPoint_mem Q _) (fam.centralPoint_mem Q a)
  obtain ⟨n, hn⟩ := hWeak F G fam.connectedReductive K rho hsmooth hcalc hMax hrho fam hK Φ hΦ Q ψ hψ u hu
  let w (q : Q₁) := ((height[q] : ℂ) ^ n)⁻¹
  have hw : AEStronglyMeasurable w ν := by
    apply Measurable.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.measurable.comp ((measurable_rationalLogHeight rhoM).comp
      (continuous_normOneQuotientInclusion F M).measurable)).pow_const n).inv
  let f := fam.unnormalizedAction Q u ψ
  have hf : fam.IsAutomorphicOn hsmooth Kinf rho Q f :=
    IsAutomorphicOn.unnormalizedAction fam hsmooth Kinf rho hψ.isAutomorphicOn ⟨u, hu⟩
  have hNorm : Integrable (fun z : K × Q₁ => ‖w z.2 * f (inc qrep[z.2] * z.1.val)‖ ^ 2)
      (fam.squareIntegrablePairingMeasure K hK.isCompact Q) := by
    simpa only [w, f, unnormalizedAction, div_eq_mul_inv, mul_assoc, mul_comm] using
      hn.integrable_norm_pow (by norm_num)
  have hslice := fam.normOneLeviSliceIntegrability Q hK.isCompact rho hsmooth hMax f hf w hw hNorm k
  refine ⟨n, ?_⟩
  apply (hslice.const_mul (fam.halfModulus Q u)⁻¹).ae_eq
  apply Eventually.of_forall
  intro q
  have hm := (q.out : normOneSubgroup F M).property
  have hinc : inc (pt a) = p (cPt a.val) := by rw [map_comp_apply_of_hom, fam.levi_centralPoint Q]
  unfold normalizedRelativeLeviSlice
  change (fam.halfModulus Q u)⁻¹ * (w q * f (inc qrep[q] * k.val)) =
    (fam.halfModulus Q (split[x] * l (pt a * qrep[q])))⁻¹ *
      ψ (fam.relativeSplitAdelicPoint Q x * inc (pt a * qrep[q]) * k.val) / (height[q] : ℂ) ^ n
  rw [map_mul l, fam.levi_centralPoint Q, ← mul_assoc split[x],
    show split[x] * cPt a.val = u from rfl, map_mul inc, hinc,
    ← fam.map_relativeParabolicSplitPoint, ← mul_assoc (p split[x]), ← map_mul p]
  unfold halfModulus
  rw [InducedInnerProductIntegrable.parameterPower_mul _ u (l qrep[q]),
    parameterPower_map_of_mem_normOne _ _ hm, mul_one]
  simp only [w, f, unnormalizedAction, div_eq_mul_inv, mul_assoc]
  ring

section Coordinates

variable {r : ℕ}
  (e : (fam.A Q).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)))

local notation "X" => (ULift (Fin r) → ℝ)
local notation "logA" => positiveLogCoordinateEquiv F T (ULift (Fin r)) e

private theorem characterLog_centralPoint (a : Z) :
    characterLog F P (cPt a.val) =
      ((realCharacterDualMap F (T).toGrp P (i ≫ fam.l Q)).comp
        (dualCoordinatesContinuousEquiv F T (ULift (Fin r)) e).symm.toLinearEquiv.toLinearMap)
        ((logA a).toAdd) := by
  rw [characterLog_map, LinearMap.comp_apply]
  change realCharacterDualMap F (T).toGrp P (i ≫ fam.l Q) (characterLog F (T).toGrp a.val) =
    realCharacterDualMap F (T).toGrp P (i ≫ fam.l Q)
      ((dualCoordinatesContinuousEquiv F T (ULift (Fin r)) e).symm
        ((dualCoordinatesContinuousEquiv F T (ULift (Fin r)) e)
          (characterLog F (T).toGrp a.val)))
  rw [ContinuousLinearEquiv.symm_apply_apply]

set_option maxHeartbeats 2200000 in
/-- The positive-centre profiles of normalized weak Levi slices have common finite interpolation
nodes and polynomially bounded continuous coefficients. The nodes and weights work for every
outer split parameter, compact point and Levi point. -/
theorem weakLeviSliceInterpolation {Φ ψ : A → ℂ}
    (hψ : fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ψ) :
    ∃ (s : ℕ) (nodes : Fin s → Z) (w : Fin s → Z → ℂ) (C : ℝ) (D : ℕ), 0 ≤ C ∧
      (∀ j, Continuous (w j)) ∧ (∀ j a, ‖w j a‖ ≤ C * (1 + ‖(logA a).toAdd‖) ^ D) ∧
      ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (a : Z) (m : B),
        fam.normalizedRelativeLeviSlice x k ψ (pt a * m) =
          ∑ j, w j a * fam.normalizedRelativeLeviSlice x k ψ (pt (nodes j) * m) := by
  classical
  obtain ⟨S, c, hS, rfl⟩ := hψ
  let B₀ := S.filter (fun lam => parameterRealPart F P lam = 0)
  let z (y : X) := (logA).symm (Multiplicative.ofAdd y)
  let linearLog := (realCharacterDualMap F (T).toGrp P (i ≫ fam.l Q)).comp
    (dualCoordinatesContinuousEquiv F T (ULift (Fin r)) e).symm.toLinearEquiv.toLinearMap
  have hlog (y : X) : characterLog F P (cPt (z y).val) = linearLog y := by
    rw [fam.characterLog_centralPoint Q e]
    change linearLog ((logA) ((logA).symm (Multiplicative.ofAdd y))).toAdd = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  choose n hn using fun lam : B₀ => hS.exponent lam.val (Finset.mem_filter.mp lam.property).1
  let phase (lam : B₀) (y : X) := parameterPower F P lam.val (cPt (z y).val)
  have hphase (lam : B₀) (y : X) : ‖phase lam y‖ = 1 := by
    have hu := (Finset.mem_filter.mp lam.property).2
    dsimp only [phase]
    rw [parameterPower, Complex.norm_exp, complexParameterPairing_re, hu, map_zero,
      LinearMap.zero_apply, Real.exp_zero]
  have hz : Continuous z := (logA).symm.continuous
  have hphaseC (lam : B₀) : Continuous (phase lam) :=
    (continuous_parameterPower lam.val).comp ((cPt).continuous.comp (continuous_subtype_val.comp hz))
  obtain ⟨s, nodes, w, C, D, hC, hw, hBound, hEval⟩ :=
    exists_modulatedPolynomial_interpolation n phase hphase hphaseC
  refine ⟨s, z ∘ nodes, fun j a => w j ((logA a).toAdd), C, D, hC,
    fun j => (hw j).comp (logA).continuous, fun j a => hBound j ((logA a).toAdd), fun x k a m => ?_⟩
  let t := fam.relativeSplitAdelicPoint Q x * inc m * k.val
  let v := (fam.halfModulus Q (split[x] * l m))⁻¹
  let f (y : X) := fam.normalizedRelativeLeviSlice x k (fam.unitaryExponentSum Q S c) (pt (z y) * m)
  let g (lam : B₀) (y : X) := fam.normalizedRelativeLeviSlice x k (c lam.val) (pt (z y) * m)
  let W (lam : B₀) := (polynomialFunctions X (n lam)).map (LinearMap.mulLeft ℂ (phase lam))
  have hg (lam : B₀) : g lam ∈ W lam := by
    obtain ⟨q, hq, hqVal⟩ := hn lam t
    refine ⟨v • (q ∘ linearLog), Submodule.smul_mem _ _ (polynomialFunctions_comp_linear linearLog hq), ?_⟩
    funext y
    have h := hqVal (cPt (z y).val) (fam.centralPoint_mem Q (z y))
    rw [parameterPower_neg, hlog y, mul_inv_eq_iff_eq_mul₀ (parameterPower_ne_zero _ _)] at h
    change phase lam y * (v * q (linearLog y)) = g lam y
    rw [show g lam y = v * fam.normalizedAction Q (cPt (z y).val) (c lam.val) t from
      fam.normalizedRelativeLeviSlice_central Q x k _ (z y) m, h]
    ring
  have hf : f = ∑ lam : B₀, g lam := by
    funext y
    simp only [f, g, unitaryExponentSum, normalizedRelativeLeviSlice, Finset.sum_apply,
      Finset.mul_sum]
    let term (lam : ComplexCharacterParameter F P) :=
      fam.normalizedRelativeLeviSlice x k (c lam) (pt (z y) * m)
    change ∑ lam ∈ B₀, term lam = ∑ lam : B₀, term lam.val
    rw [← Finset.attach_eq_univ]
    exact (Finset.sum_attach B₀ term).symm
  have hfW : f ∈ ⨆ lam, W lam := by
    rw [hf]
    exact Submodule.sum_mem _ fun lam _ => le_iSup W lam (hg lam)
  have h := hEval f hfW ((logA a).toAdd)
  have ha : z ((logA a).toAdd) = a := (logA).symm_apply_apply a
  change fam.normalizedRelativeLeviSlice x k (fam.unitaryExponentSum Q S c)
      (pt (z ((logA a).toAdd)) * m) =
      ∑ j, w j ((logA a).toAdd) * fam.normalizedRelativeLeviSlice x k (fam.unitaryExponentSum Q S c)
        (pt (z (nodes j)) * m) at h
  rwa [ha] at h

end Coordinates

set_option maxHeartbeats 1400000 in
private theorem continuous_normalizedRelativeLeviSlice (x : fam.relativeSimpleRoots Q → ℝ)
    (k : K) {f : A → ℂ} (hf : Continuous f) : Continuous (fam.normalizedRelativeLeviSlice x k f) := by
  unfold normalizedRelativeLeviSlice halfModulus
  have hδ := (InducedInnerProductIntegrable.continuous_parameterPower (halfModulusParameter F P)).comp
    (continuous_const.mul (l).continuous : Continuous fun m : B => split[x] * l m)
  exact (hδ.inv₀ (fun _ => parameterPower_ne_zero _ _)).mul
    (hf.comp ((continuous_const.mul (inc).continuous).mul_const k.val))

set_option maxHeartbeats 1700000 in
private theorem isLeftInvariantUnder_normalizedRelativeLeviSlice (x : fam.relativeSimpleRoots Q → ℝ)
    (k : K) {f : A → ℂ} (hf : fam.IsAutomorphicOn hsmooth Kinf rho Q f) :
    IsLeftInvariantUnder F M Γ (fam.normalizedRelativeLeviSlice x k f) := by
  intro r hr m
  have hn := rationalSubgroup_le_normOneSubgroup F M hr
  let a := fam.relativeSplitAdelicPoint Q x
  have hc (v : B) : Commute a (inc v) :=
    (positivePointMap_commute F M T i (fam.isCompatible Q).splitComponent.1.2
      ((fam.relativeSplitCoordinatesEquiv Q).symm x).val v).map inc
  have h (v : B) : a * inc v * k.val = inc v * (a * k.val) :=
    congrArg (· * k.val) (hc v).eq |>.trans (mul_assoc _ _ _)
  unfold normalizedRelativeLeviSlice halfModulus
  simp only [map_mul l, InducedInnerProductIntegrable.parameterPower_mul,
    parameterPower_map_of_mem_normOne _ _ hn, one_mul]
  change _ * f (a * inc (r * m) * k.val) = _ * f (a * inc m * k.val)
  rw [h, h]
  congr 1
  simpa only [map_comp_apply_of_hom] using form_rational_mul hf.1 hr m (a * k.val)

/-- The weighted norm-one estimates for actual weak constant terms imply weighted square
integrability on the full intrinsic Levi quotient for each normalized translated slice. -/
def WeightedNormalizedWeakLeviSliceStatement : Prop :=
  WeakConstantTermLeviTemperedStatement → 0 < N → IsClosedSubgroup rho →
  IsIwasawaCompact (fam.p fam.bot) K → IsMaximalCompactSubgroup F G K →
  ∀ (Φ ψ : A → ℂ), IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
    fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ψ →
    ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K),
      ∃ n : ℕ, MemLp (fun q : RationalQuotient F M =>
        fam.normalizedRelativeLeviSlice x k ψ q.out / (σ q : ℂ) ^ n) 2
        (rationalQuotientHaarMeasure F M)

set_option maxHeartbeats 5000000 in
theorem weightedNormalizedWeakLeviSlice : fam.WeightedNormalizedWeakLeviSliceStatement Q rho hsmooth hcalc
    (K := K) := by
  intro hWeak hN hrho hK hMax Φ ψ hΦ hψ x k
  classical
  let g := fam.normalizedRelativeLeviSlice x k ψ
  have hψAut := hψ.isAutomorphicOn
  have hg := fam.continuous_normalizedRelativeLeviSlice Q x k hψAut.2.1.1
  have hginv := fam.isLeftInvariantUnder_normalizedRelativeLeviSlice Q rho hsmooth x k hψAut
  have hM := (fam.isCompatible Q).levi.isConnectedReductive
  have htor := (fam.isCompatible Q).splitComponent
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM htor
  let : (characterRestrict i).range.FiniteIndex := htor.finiteIndex_range_characterRestrict hM
  have hrhoM : IsClosedSubgroup rhoM :=
    ((fam.isCompatible Q).levi.isClosedSubgroup.comp (fam.isCompatible Q).parabolic.isClosedSubgroup).comp hrho
  obtain ⟨J, _, ⟨e₀⟩⟩ := htor.1.1.1
  let : Fintype J := Fintype.ofFinite J
  let r := Fintype.card J
  let t : ULift (Fin r) ≃ J := Equiv.ulift.trans (Fintype.equivFin J).symm
  let e : (T).toGrp ≅ splitTorus (Spec (CommRingCat.of F)) (ULift (Fin r)) :=
    e₀ ≪≫ LocalSplitCell.exponentEquivGroupIso _ (LinearEquiv.funCongrLeft ℤ ℤ t)
  let logA := positiveLogCoordinateEquiv F T (ULift (Fin r)) e
  obtain ⟨s, nodes, w, C, D, hC, _, hBound, hEval⟩ := fam.weakLeviSliceInterpolation Q rho hsmooth e hψ
  have hInterp (a : Z) (m : B) : ‖g (pt a * m)‖ ≤
      (1 + ‖(logA a).toAdd‖) ^ D * (C * ∑ j, ‖g (pt (nodes j) * m)‖) := by
    change ‖fam.normalizedRelativeLeviSlice x k ψ (pt a * m)‖ ≤ _
    rw [hEval x k a m]
    calc
      _ ≤ ∑ j, ‖w j a * g (pt (nodes j) * m)‖ := norm_sum_le _ _
      _ ≤ ∑ j, (C * (1 + ‖(logA a).toAdd‖) ^ D) * ‖g (pt (nodes j) * m)‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hBound j a) (norm_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  choose n hn using fun j => fam.memLp_normalizedRelativeWeakLeviSlice_centralPoint Q rho hsmooth hcalc
    hK hWeak hMax hrho hΦ hψ x k (nodes j)
  let hq (q : Q₁) := height[q]
  let v (j : Fin s) (q : Q₁) := ‖g (pt (nodes j) * qrep[q])‖
  let m := Finset.univ.sup n
  have hqMeas : Measurable hq := (measurable_rationalLogHeight rhoM).comp
    (continuous_normOneQuotientInclusion F M).measurable
  have hWeighted (j : Fin s) : MemLp (fun q : Q₁ => v j q / hq q ^ m) 2 ν := by
    have h₀ : MemLp (fun q : Q₁ => v j q / hq q ^ n j) 2 ν := by
      refine MemLp.ae_eq (Eventually.of_forall fun q => ?_) (hn j).norm
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg
        (zero_le_one.trans (one_le_rationalLogHeight rhoM _))]
    have hv : AEStronglyMeasurable (v j) ν := by
      refine (h₀.aestronglyMeasurable.mul (hqMeas.pow_const (n j)).aestronglyMeasurable).congr
        (Eventually.of_forall fun q => ?_)
      exact div_mul_cancel₀ _ (pow_pos (zero_lt_one.trans_le (one_le_rationalLogHeight rhoM _)) _).ne'
    refine h₀.mono' (hv.div₀ (hqMeas.pow_const m).aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    have hq₁ : 1 ≤ hq q := one_le_rationalLogHeight rhoM _
    have hp : 0 < hq q ^ n j := pow_pos (zero_lt_one.trans_le hq₁) _
    have hvq : 0 ≤ v j q := norm_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg hvq (pow_nonneg (zero_le_one.trans hq₁) _))]
    exact div_le_div_of_nonneg_left hvq hp (pow_le_pow_right₀ hq₁ (Finset.le_sup (Finset.mem_univ j)))
  let b (q : Q₁) := C * ∑ j, v j q
  have hb : MemLp (fun q : Q₁ => b q / hq q ^ m) 2 ν := by
    have hsum := memLp_finsetSum (s := (Finset.univ : Finset (Fin s))) (fun j _ => hWeighted j)
    refine (hsum.const_mul C).ae_eq (Eventually.of_forall fun q => ?_)
    simp only [b, mul_div_assoc, Finset.sum_div]
  refine centralProductLogSquareIntegrability rhoM T i e hi htor.1.2 hN hrhoM g hg hginv D m b hb ?_
  intro a q
  let D₀ := rationalQuotientDecomposition F M T i hi (ULift (Fin r)) e htor.1.2
  let v₁ := (q.out : normOneSubgroup F M)
  have hrep : D₀ (a, q) = LeftCosetSpace.mk Γ (pt a * v₁.val) := by
    rw [← show LeftCosetSpace.mk (rationalNormOneSubgroup F M) v₁ = q from Quotient.out_eq q]
    exact rationalQuotientDecomposition_mk F M T i hi (ULift (Fin r)) e htor.1.2 a v₁
  change ‖g (D₀ (a, q)).out‖ ≤ _
  rw [hrep, InducedInnerProductSesquilinear.out_mk_apply Γ g hginv]
  have hb₀ : 0 ≤ b q := mul_nonneg hC (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [abs_of_nonneg hb₀]
  exact hInterp a v₁.val

end StandardParabolicFamily
end Langlands.Global
