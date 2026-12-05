import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.HarmonicAnalysis.UnitConjugation.CartanPositiveCutoffLogBound
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierCartanCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.PairingUnitHaar

/-! # Logarithmic domination of elliptic Fourier truncations on a Cartan saturation -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function HarishChandraSchwartz IdempotentCentralizer MeasureTheory QuotientIntegration Set
open LinearHaarScaling.Internal (absE)

universe u v

private theorem log_ceil_mul_bound
    (M L κ : ℝ) (hM : 1 ≤ M) (hL : 1 ≤ L) (hκ : 0 < κ) (N P : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 < t →
      let R := max 1 t⁻¹
      let d := ⌈M * R ^ N⌉₊
      ∀ s : ℝ, 1 ≤ s → s ≤ L * R ^ P →
        1 ≤ (d : ℝ) ∧
        1 + Real.log (((d : ℝ) * s) ^ 2) ≤ B * (1 + |Real.log (t ^ κ)|) := by
  let C := (M + 1) * L
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by linarith) hL
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let a := 1 + 2 * Real.log C
  let b := 2 * (↑(N + P) : ℝ) / κ
  have ha : 0 ≤ a := add_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.log_nonneg hC))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨a + b, add_nonneg ha hb, ?_⟩
  intro t ht R d s hs hS
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hPow : 1 ≤ R ^ N := one_le_pow₀ hR
  have hMR : 1 ≤ M * R ^ N := one_le_mul_of_one_le_of_one_le hM hPow
  have hd : 1 ≤ (d : ℝ) := hMR.trans (Nat.le_ceil _)
  have hdU : (d : ℝ) ≤ (M + 1) * R ^ N := by
    have hCeil : (d : ℝ) < M * R ^ N + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hMR)
    refine hCeil.le.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add_right hPow _
  have hds : (d : ℝ) * s ≤ C * R ^ (N + P) := calc
    _ ≤ ((M + 1) * R ^ N) * (L * R ^ P) :=
      mul_le_mul hdU hS (zero_le_one.trans hs) (by positivity)
    _ = _ := by rw [pow_add]; dsimp only [C]; ring
  have hLog := Real.log_le_log
    (pow_pos (mul_pos (zero_lt_one.trans_le hd) (zero_lt_one.trans_le hs)) 2)
    (pow_le_pow_left₀ (by positivity) hds 2)
  rw [Real.log_pow, Real.log_pow, Real.log_mul hC0.ne' (pow_pos hR0 _).ne', Real.log_pow] at hLog
  have hLogR : Real.log R ≤ |Real.log t| := by
    by_cases h : t⁻¹ ≤ 1
    · change Real.log (max 1 t⁻¹) ≤ _
      rw [max_eq_left h, Real.log_one]
      exact abs_nonneg _
    · change Real.log (max 1 t⁻¹) ≤ _
      rw [max_eq_right (le_of_not_ge h), Real.log_inv]
      exact neg_le_abs _
  have hAbs : |Real.log (t ^ κ)| = κ * |Real.log t| := by
    rw [Real.log_rpow ht, abs_mul, abs_of_pos hκ]
  refine ⟨hd, ?_⟩
  calc
    _ ≤ a + (2 * (↑(N + P) : ℝ)) * |Real.log t| := by
      have h := mul_le_mul_of_nonneg_left hLogR (show 0 ≤ (↑(N + P) : ℝ) by positivity)
      dsimp only [a]
      rw [Real.log_pow, Nat.cast_add]
      rw [Nat.cast_add] at h
      norm_num at hLog ⊢
      nlinarith only [hLog, h]
    _ = a + b * |Real.log (t ^ κ)| := by
      rw [hAbs]
      dsimp only [b]
      field_simp [hκ.ne']
    _ ≤ (a + b) * (1 + |Real.log (t ^ κ)|) := by
      nlinarith only [hb, mul_nonneg ha (abs_nonneg (Real.log (t ^ κ)))]

/-- On a compact part of a fixed regular Cartan saturation, elliptic Fourier
truncations stabilize and satisfy the logarithmic discriminant majorant. -/
def EllipticFourierCartanDominationStatement : Prop :=
  NormalizedCartanOrbitalBoundStatement.{u, v} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    letI : CompleteSpace F := LocalGalois.localNormedField_complete F
    letI : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
    letI : NormedRing A := leftRegularNormedRing (Module.finBasis F A)
    letI : NormedAlgebra F A := leftRegularNormedAlgebra (Module.finBasis F A)
    letI : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    letI : ProperSpace A := FiniteDimensional.proper F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    let D := unitQuotientNormExhaustion (Subgroup.center Aˣ)
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (g : SchwartzBruhat A),
      support (g : A → ℂ) ⊆ {y | IsEllipticElement y} →
      let f := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      let avg (n : ℕ) (Y : A) := ∫ q in D n, f (centralQuotientConjugation F q Y) ∂ν
      ∀ x ∈ regularSet F A, ∀ K : Set A, IsCompact K →
      ∃ (M : ℝ) (m : ℕ), 0 ≤ M ∧ ∀ y ∈ K, y ∈ regularSet F A → Commute x y →
        ∀ Y ∈ K, (∃ w : Aˣ, conjugationHomeomorph w y = Y) →
          ∃ d : ℕ, ∀ n : ℕ, avg n Y = avg (min n d) Y ∧
            ‖avg n Y‖ ≤ M * (1 + |Real.log (absE (adjointEta F Y)).toReal|) ^ m /
              Real.sqrt (absE (adjointEta F Y)).toReal

/-- The logarithmic Cartan majorant for elliptic Fourier truncations also
dominates a continuous weight of norm at most one fixed by small right shifts. -/
def EllipticFourierWeightedCartanDominationStatement : Prop :=
  NormalizedCartanOrbitalBoundStatement.{u, v} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    letI : CompleteSpace F := LocalGalois.localNormedField_complete F
    letI : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
    letI : NormedRing A := leftRegularNormedRing (Module.finBasis F A)
    letI : NormedAlgebra F A := leftRegularNormedAlgebra (Module.finBasis F A)
    letI : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    letI : ProperSpace A := FiniteDimensional.proper F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    let D := unitQuotientNormExhaustion (Subgroup.center Aˣ)
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (w : Q → ℂ), Continuous w → (∀ q, ‖w q‖ ≤ 1) →
      ∀ V : Set Aˣ, IsOpen V → (1 : Aˣ) ∈ V →
      (∀ (q : Q) (t : Aˣ), t ∈ V → w (q * (t : Q)) = w q) →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (g : SchwartzBruhat A),
      support (g : A → ℂ) ⊆ {y | IsEllipticElement y} →
      let f := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      let avg (n : ℕ) (Y : A) :=
        ∫ q in D n, w q * f (centralQuotientConjugation F q Y) ∂ν
      ∀ x ∈ regularSet F A, ∀ K : Set A, IsCompact K →
      ∃ (M : ℝ) (m : ℕ), 0 ≤ M ∧ ∀ y ∈ K, y ∈ regularSet F A → Commute x y →
        ∀ Y ∈ K, (∃ a : Aˣ, conjugationHomeomorph a y = Y) →
          ∃ d : ℕ, ∀ n : ℕ, avg n Y = avg (min n d) Y ∧
            ‖avg n Y‖ ≤ M * (1 + |Real.log (absE (adjointEta F Y)).toReal|) ^ m /
              Real.sqrt (absE (adjointEta F Y)).toReal

set_option maxHeartbeats 1100000 in
theorem ellipticFourierWeightedCartanDomination :
    EllipticFourierWeightedCartanDominationStatement.{u, v} := by
  classical
  intro hNorm F _ _ _ _ _ A _ _ _ _ _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let basis := Module.finBasis F A
  let : NormedRing A := leftRegularNormedRing basis
  let : NormedAlgebra F A := leftRegularNormedAlgebra basis
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : ProperSpace A := FiniteDimensional.proper F A
  intro Q D _ _ ν _ W hW hWNorm V hV hVOne hWShift ψ B hB μ g hg f avg x hx K hK
  have : Nonempty (Fin (Module.finrank F A)) :=
    Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := F) (M := A))
  have hSize (w : Aˣ) : Langlands.Archimedean.unitHeight w = glNorm (leftRegularUnitMatrix basis w) := by
    change max 1 (max ‖(w : A)‖ ‖((w⁻¹ : Aˣ) : A)‖) = _
    rw [leftRegularAlgebraNorm (F := F) (A := A) basis w, max_eq_right (one_le_glNorm _)]
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  have : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  have hZ : IsClosed (Subgroup.center Aˣ : Set Aˣ) := by
    have hEq : (Subgroup.center Aˣ : Set Aˣ) = ⋂ u : Aˣ, {v | u * v = v * u} := by
      ext v
      simp [Subgroup.mem_center_iff]
    rw [hEq]
    exact isClosed_iInter fun u => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have : T1Space Q := QuotientGroup.t1Space_iff.mpr hZ
  let : MeasurableSpace Aˣ := borel Aˣ
  let : BorelSpace Aˣ := ⟨rfl⟩
  let μG : Measure Aˣ := Measure.haar
  have : μG.IsMulRightInvariant := pairingUnitHaarUnimodularity F A B μG hB
  let C := Subalgebra.centralizer F ({x} : Set A)
  let H := conjugationCentralizer x
  have hC : ∀ y z : C, y * z = z * y := (regularCentralizerStructure F A x hx).2.2.1
  have hH : IsClosed (H : Set Aˣ) := by
    have hEq : (H : Set Aˣ) = {g : Aˣ | (g : A) * x = x * (g : A)} :=
      Set.ext (mem_conjugationCentralizer_iff x)
    rw [hEq]
    exact isClosed_eq (Units.continuous_val.mul_const x) (continuous_const.mul Units.continuous_val)
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := _root_.Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let μH : Measure H := Measure.haar
  have : μH.IsMulRightInvariant := by
    constructor
    intro u
    have hm (v : H) : ((v : Aˣ) : A) ∈ C :=
      (mem_centralizer_singleton_iff F).2
        ((mem_conjugationCentralizer_iff x v.val).1 v.property).symm
    have hEq : (· * u) = (u * ·) := funext fun v => by
      apply Subtype.ext
      apply Units.ext
      exact congrArg Subtype.val (hC ⟨_, hm v⟩ ⟨_, hm u⟩)
    rw [hEq, map_mul_left_eq_self]
  obtain ⟨νH, hνH⟩ := compatibleMeasureExists H hH μG μH
  obtain ⟨R, m, hR, hPos⟩ := cartanPositiveCutoffLogBound hNorm F A x hx hC μG μH νH hνH ν f
  obtain ⟨M₀, N, hM₀, hCut⟩ :=
    ellipticFourierWeightedCartanCutoff F A ν W hW V hV hVOne hWShift ψ B hB μ g hg x hx K hK
  obtain ⟨L, P, hL, hHeight⟩ := cartanConjugatorHeight F A basis x hx K hK
  obtain ⟨_, κ, hκ, hAbs⟩ := haarAbsoluteValueComparison F
  obtain ⟨T, hT, hCalc⟩ := log_ceil_mul_bound M₀ L κ hM₀ hL hκ N P
  refine ⟨R * T ^ m, m, by positivity, ?_⟩
  intro y hyK hy hxy Y hY ⟨u, hu⟩
  obtain ⟨w, hw, hSizeW⟩ := hHeight y hyK hy hxy u (show conjugationHomeomorph u y ∈ K from hu ▸ hY)
  have hwY : conjugationHomeomorph w y = Y :=
    (show conjugationHomeomorph w y = conjugationHomeomorph u y from hw).trans hu
  have hwSize : Langlands.Archimedean.unitHeight w ≤ L * (max 1 ‖adjointEta F y‖⁻¹) ^ P := (hSize w).trans_le hSizeW
  let yC : C := ⟨y, (mem_centralizer_singleton_iff F).2 hxy⟩
  let d : ℕ := ⌈M₀ * (max 1 ‖adjointEta F y‖⁻¹) ^ N⌉₊
  obtain ⟨hd, hLog⟩ := hCalc ‖adjointEta F y‖ (norm_pos_iff.mpr hy)
    (Langlands.Archimedean.unitHeight w) (Langlands.Archimedean.one_le_unitHeight w) hwSize
  have hdisc : adjointEta F Y = adjointEta F y := by
    rw [← hwY]
    exact adjointEta_conj F w y
  have hLog' : 1 + Real.log (((d : ℝ) * Langlands.Archimedean.unitHeight w) ^ 2) ≤
      T * (1 + |Real.log (absE (adjointEta F Y)).toReal|) := by
    rw [hdisc, hAbs]
    exact hLog
  have hLog0 : 0 ≤ 1 + Real.log (((d : ℝ) * Langlands.Archimedean.unitHeight w) ^ 2) :=
    add_nonneg zero_le_one (Real.log_nonneg (one_le_pow₀
      (one_le_mul_of_one_le_of_one_le hd (Langlands.Archimedean.one_le_unitHeight w))))
  refine ⟨d, fun n => ?_⟩
  obtain ⟨hStable, hBound⟩ := hCut y hyK hy hxy Y hY ⟨w, hwY⟩ n
  refine ⟨hStable, hBound.trans ?_⟩
  have hPositive := hPos yC hy (d : ℝ) hd (D d)
    (D.isCompact d).isClosed.measurableSet (by rfl) w
  change (∫ q in D d, ‖f (centralQuotientConjugation F q (conjugationHomeomorph w y))‖ ∂ν) ≤
    R * (1 + Real.log (((d : ℝ) * Langlands.Archimedean.unitHeight w) ^ 2)) ^ m /
      Real.sqrt (absE (adjointEta F y)).toReal at hPositive
  rw [hwY, ← hdisc] at hPositive
  have hUnweighted : IntegrableOn (fun q : Q => ‖f (centralQuotientConjugation F q Y)‖) (D d) ν :=
    (f.continuous.comp ((continuous_centralQuotientConjugation F).comp
      (continuous_id.prodMk continuous_const))).norm.continuousOn.integrableOn_compact (D.isCompact d)
  have hCompare :
      (∫ q in D d, ‖W q * f (centralQuotientConjugation F q Y)‖ ∂ν) ≤
        ∫ q in D d, ‖f (centralQuotientConjugation F q Y)‖ ∂ν := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hUnweighted
    exact ae_of_all _ fun q => (norm_mul _ _).le.trans
      (mul_le_of_le_one_left (norm_nonneg _) (hWNorm q))
  refine hCompare.trans (hPositive.trans ?_)
  rw [mul_assoc R, ← mul_pow]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog0 hLog' m) hR) (Real.sqrt_nonneg _)

theorem ellipticFourierCartanDomination : EllipticFourierCartanDominationStatement.{u, v} := by
  intro hNorm F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ Q D _ _ ν _ ψ B hB μ g hg f avg x hx K hK
  simpa only [one_mul] using
    ellipticFourierWeightedCartanDomination hNorm F A ν (fun _ => 1) continuous_const
      (fun _ => le_of_eq norm_one) univ isOpen_univ (mem_univ _) (fun _ _ _ => rfl)
      ψ B hB μ g hg x hx K hK

end Langlands.HarmonicAnalysis.UnitConjugation
