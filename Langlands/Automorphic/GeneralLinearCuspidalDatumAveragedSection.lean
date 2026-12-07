import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedSlices
import Langlands.Automorphic.GeneralLinearCuspidalDatumHeightRegularity
import Langlands.Automorphic.FiniteLevelSlices
import Langlands.Global.ArchimedeanCompactWeightedAverage
import Langlands.Global.ArchimedeanCharacterMultiplier
import Langlands.Global.FiniteAdelicGL.StandardIntegralCompact

/-! # Compact averages of translated sections of a cuspidal datum are sections

Let `φ` be a section of a cuspidal datum of `GL_n`, `a` an adelic point, `w` a weight on the
archimedean standard compact subgroup with finite-dimensional left translation orbit and `χ0` a
smooth function of the height. The average
`Θ g = ∫ w(κ) χ0(c_a(g κ)) φ(g κ a) dκ`, where `c_a(g) = pr H(g a) - pr H(g)`, is again a
section of the cuspidal datum. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.Global.AdelicBlockParabolic
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.AdelicBlockScalarSections Langlands.CompactRepresentativeWeights

attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace

local notation "μK" s => Langlands.Analysis.compactProbabilityHaar (standardInfiniteCompact _ s)

section Slices

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- A function with smooth archimedean slices and an open finite-level right stabilizer is
continuous. -/
theorem continuous_of_smooth_slices (f : AdelicGL F n → ℂ)
    (h1 : ∀ b : FiniteAdelicGL F n, (fun x => f (AdelicGL.pair F n x b)) ∈
      ArchimedeanGL.smoothFunctions F n)
    (J : OpenSubgroup (FiniteAdelicGL F n))
    (h2 : ∀ (j : J) (g : AdelicGL F n), f (g * AdelicGL.ofFinite F n j.val) = f g) :
    Continuous f := by
  let Fs : FiniteAdelicGL F n → ArchimedeanGL.SmoothFunctions F n := fun b => ⟨_, h1 b⟩
  have hFs : ∀ (b : FiniteAdelicGL F n) (l : J), Fs (b * l.val) = Fs b := by
    intro b l
    apply Subtype.ext
    funext x
    change f (AdelicGL.pair F n x (b * l.val)) = f (AdelicGL.pair F n x b)
    rw [← h2 l (AdelicGL.pair F n x b), AdelicGL.pair_mul_right, AdelicGL.infinite_ofFinite,
      AdelicGL.finite_ofFinite, mul_one]
  have h := continuous_evaluateSmoothSlices F n Fs J hFs
  convert h using 1
  funext x
  change f x = f (AdelicGL.pair F n (AdelicGL.infinite F n x) (AdelicGL.finite F n x))
  rw [AdelicGL.pair_projections]

/-- A finite adelic point moves past an adelic point by conjugation of the finite part. -/
theorem ofFinite_mul_eq_mul_ofFinite (j : FiniteAdelicGL F n) (a : AdelicGL F n) :
    AdelicGL.ofFinite F n j * a = a * AdelicGL.ofFinite F n
      ((AdelicGL.finite F n a)⁻¹ * j * AdelicGL.finite F n a) := by
  apply AdelicGL.ext_infinite_finite F n
  · rw [map_mul, map_mul, AdelicGL.infinite_ofFinite, AdelicGL.infinite_ofFinite, one_mul,
      mul_one]
  · rw [map_mul, map_mul, AdelicGL.finite_ofFinite, AdelicGL.finite_ofFinite]
    group

theorem ofFinite_mem_standardCompact {j : FiniteAdelicGL F n}
    (hj : j ∈ FiniteAdelicGL.standardIntegral F n) :
    AdelicGL.ofFinite F n j ∈ standardCompact F n := by
  refine (mem_standardCompact_iff F n _).mpr ⟨?_, ?_⟩
  · rw [AdelicGL.infinite_ofFinite]
    exact one_mem _
  · rw [AdelicGL.finite_ofFinite]
    exact hj

/-- The open subgroup of finite points whose conjugates by `t` lie in `L`. -/
def conjOpenSubgroup (t : FiniteAdelicGL F n) (L : OpenSubgroup (FiniteAdelicGL F n)) :
    OpenSubgroup (FiniteAdelicGL F n) :=
  L.comap (MulAut.conj t⁻¹).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const)

theorem mem_conjOpenSubgroup {t : FiniteAdelicGL F n} {L : OpenSubgroup (FiniteAdelicGL F n)}
    {j : FiniteAdelicGL F n} (hj : j ∈ conjOpenSubgroup t L) : t⁻¹ * j * t ∈ L := by
  have h : (MulAut.conj t⁻¹) j ∈ L := hj
  simpa only [MulAut.conj_apply, inv_inv] using h

end Slices

section Average

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)

/-- The weight `ω(g, κ) = w(κ) χ0(c_a(g κ))` of a height profile. -/
def heightProfileWeight (w : C(standardInfiniteCompact F n, ℂ)) (χ0 : (Fin k → ℝ) → ℂ)
    (a g : AdelicGL F n) (κ : standardInfiniteCompact F n) : ℂ :=
  w κ * χ0 (cuspidalDatumHeightShift d hd a (g * AdelicGL.ofInfinite F n κ.val))

omit [CompactSpace (AdeleQuotient F)] in
/-- The archimedean slices of the average are smooth. -/
theorem compactAveragedSection_slice_mem_smoothFunctions (φ : AdelicGL F n → ℂ)
    (hφ : ∀ b : FiniteAdelicGL F n, (fun x => φ (AdelicGL.pair F n x b)) ∈
      ArchimedeanGL.smoothFunctions F n)
    (w : C(standardInfiniteCompact F n, ℂ)) (χ0 : (Fin k → ℝ) → ℂ)
    (hχ0 : ContDiff ℝ (⊤ : ℕ∞) χ0) (a : AdelicGL F n) (b : FiniteAdelicGL F n) :
    (fun x => compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a
      (AdelicGL.pair F n x b)) ∈ ArchimedeanGL.smoothFunctions F n := by
  let f₁ : ArchimedeanGL.SmoothFunctions F n :=
    ⟨_, heightShiftProfile_mem_smoothFunctions d hd χ0 hχ0 a b⟩
  let f₂ : ArchimedeanGL.SmoothFunctions F n :=
    ArchimedeanGL.smoothRightAction F n (AdelicGL.infinite F n a)
      ⟨_, hφ (b * AdelicGL.finite F n a)⟩
  let f : ArchimedeanGL.SmoothFunctions F n := ⟨_, ArchimedeanGL.mul_mem_smoothFunctions f₁ f₂⟩
  have h := ArchimedeanGL.CompactWeightedAverage.average_mem_smoothFunctions (μK n) w f
  convert h using 1
  funext x
  refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
  have hpk : AdelicGL.pair F n x b * AdelicGL.ofInfinite F n κ.val =
      AdelicGL.pair F n (x * κ.val) b := by
    rw [AdelicGL.pair_mul_right, AdelicGL.infinite_ofInfinite, AdelicGL.finite_ofInfinite,
      mul_one]
  change w κ * χ0 (cuspidalDatumHeightShift d hd a
      (AdelicGL.pair F n x b * AdelicGL.ofInfinite F n κ.val)) *
      φ (AdelicGL.pair F n x b * AdelicGL.ofInfinite F n κ.val * a) =
    w κ * (χ0 (cuspidalDatumHeightShift d hd a (AdelicGL.pair F n (x * κ.val) b)) *
      φ (AdelicGL.pair F n (x * κ.val * AdelicGL.infinite F n a)
        (b * AdelicGL.finite F n a)))
  rw [hpk, AdelicGL.pair_mul_right, mul_assoc]

/-- The finite-level stabilizer of the average: finite points in the standard integral subgroup
whose conjugates by the finite part of `a` lie in the standard integral subgroup and in the
stabilizer `J` of the section. -/
def averagedStabilizer (a : AdelicGL F n) (J : OpenSubgroup (FiniteAdelicGL F n)) :
    OpenSubgroup (FiniteAdelicGL F n) :=
  FiniteAdelicGL.standardIntegral F n ⊓
    conjOpenSubgroup (AdelicGL.finite F n a) (FiniteAdelicGL.standardIntegral F n ⊓ J)

omit [CompactSpace (AdeleQuotient F)] in
/-- The average is right invariant under `averagedStabilizer a J`. -/
theorem compactAveragedSection_mul_ofFinite (φ : AdelicGL F n → ℂ)
    (J : OpenSubgroup (FiniteAdelicGL F n))
    (hJ : ∀ (j : J) (g : AdelicGL F n), φ (g * AdelicGL.ofFinite F n j.val) = φ g)
    (w : C(standardInfiniteCompact F n, ℂ)) (χ0 : (Fin k → ℝ) → ℂ) (a : AdelicGL F n)
    (j : averagedStabilizer a J) (g : AdelicGL F n) :
    compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a
        (g * AdelicGL.ofFinite F n j.val) =
      compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a g := by
  obtain ⟨hj₁, hj₂⟩ := j.property
  have hj₂' := mem_conjOpenSubgroup hj₂
  set j' := (AdelicGL.finite F n a)⁻¹ * j.val * AdelicGL.finite F n a with hj'
  refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
  have hcomm : g * AdelicGL.ofFinite F n j.val * AdelicGL.ofInfinite F n κ.val =
      g * AdelicGL.ofInfinite F n κ.val * AdelicGL.ofFinite F n j.val := by
    have h : AdelicGL.ofFinite F n j.val * AdelicGL.ofInfinite F n κ.val =
        AdelicGL.ofInfinite F n κ.val * AdelicGL.ofFinite F n j.val := by
      simp only [AdelicGL.ofFinite_eq_pair, AdelicGL.ofInfinite_eq_pair, AdelicGL.pair_mul,
        one_mul, mul_one]
    rw [mul_assoc, mul_assoc, h]
  have hmov : g * AdelicGL.ofInfinite F n κ.val * AdelicGL.ofFinite F n j.val * a =
      g * AdelicGL.ofInfinite F n κ.val * a * AdelicGL.ofFinite F n j' := by
    rw [mul_assoc _ (AdelicGL.ofFinite F n j.val), ofFinite_mul_eq_mul_ofFinite, ← mul_assoc]
  have hK₁ := ofFinite_mem_standardCompact hj₁
  have hK₂ := ofFinite_mem_standardCompact (F := F) (n := n) hj₂'.1
  have hc : cuspidalDatumHeightShift d hd a
      (g * AdelicGL.ofInfinite F n κ.val * AdelicGL.ofFinite F n j.val) =
      cuspidalDatumHeightShift d hd a (g * AdelicGL.ofInfinite F n κ.val) := by
    unfold cuspidalDatumHeightShift
    rw [hmov, cuspidalDatumHeight_mul_standardCompact d hd _ _ hK₂,
      cuspidalDatumHeight_mul_standardCompact d hd _ _ hK₁]
  change w κ * χ0 (cuspidalDatumHeightShift d hd a
      (g * AdelicGL.ofFinite F n j.val * AdelicGL.ofInfinite F n κ.val)) *
      φ (g * AdelicGL.ofFinite F n j.val * AdelicGL.ofInfinite F n κ.val * a) =
    w κ * χ0 (cuspidalDatumHeightShift d hd a (g * AdelicGL.ofInfinite F n κ.val)) *
      φ (g * AdelicGL.ofInfinite F n κ.val * a)
  rw [hcomm, hc, hmov, hJ ⟨j', hj₂'.2⟩]

end Average

section Finite

variable {F : Type} [Field F] [NumberField F] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n)

theorem continuous_heightProfileIntegrand {φ : AdelicGL F n → ℂ} (hφ : Continuous φ)
    (w : C(standardInfiniteCompact F n, ℂ)) {χ0 : (Fin k → ℝ) → ℂ} (hχ0 : Continuous χ0)
    (a g : AdelicGL F n) :
    Continuous fun κ : standardInfiniteCompact F n =>
      heightProfileWeight d hd w χ0 a g κ * φ (g * AdelicGL.ofInfinite F n κ.val * a) := by
  have hκ : Continuous fun κ : standardInfiniteCompact F n =>
      g * AdelicGL.ofInfinite F n κ.val :=
    continuous_const.mul ((AdelicGL.ofInfinite F n).continuous.comp continuous_subtype_val)
  exact (w.continuous.mul (hχ0.comp ((continuous_cuspidalDatumHeightShift d hd a).comp hκ))).mul
    (hφ.comp (hκ.mul continuous_const))

/-- The average as a linear function of the compact weight. -/
def averagedSectionLinear {φ : AdelicGL F n → ℂ} (hφ : Continuous φ) {χ0 : (Fin k → ℝ) → ℂ}
    (hχ0 : Continuous χ0) (a : AdelicGL F n) :
    C(standardInfiniteCompact F n, ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ) where
  toFun w := compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a
  map_add' w₁ w₂ := by
    funext g
    have h₁ := (continuous_heightProfileIntegrand d hd hφ w₁ hχ0 a g).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μK n)
    have h₂ := (continuous_heightProfileIntegrand d hd hφ w₂ hχ0 a g).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μK n)
    refine Eq.trans ?_ (integral_add h₁ h₂)
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    change (w₁ κ + w₂ κ) * _ * _ = w₁ κ * _ * _ + w₂ κ * _ * _
    ring
  map_smul' c w := by
    funext g
    refine Eq.trans ?_ (integral_const_mul c _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    change (c * w κ) * _ * _ = c * (w κ * _ * _)
    ring

theorem averagedSectionLinear_apply {φ : AdelicGL F n → ℂ} (hφ : Continuous φ)
    {χ0 : (Fin k → ℝ) → ℂ} (hχ0 : Continuous χ0) (a : AdelicGL F n)
    (w : C(standardInfiniteCompact F n, ℂ)) :
    averagedSectionLinear d hd hφ hχ0 a w =
      compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a := rfl

/-- Right translation by an archimedean compact point moves the weight by left translation. -/
theorem compactAveragedSection_mul_ofInfinite (φ : AdelicGL F n → ℂ)
    (w : C(standardInfiniteCompact F n, ℂ)) (χ0 : (Fin k → ℝ) → ℂ) (a : AdelicGL F n)
    (q : standardInfiniteCompact F n) (g : AdelicGL F n) :
    compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a
        (g * AdelicGL.ofInfinite F n q.val) =
      compactAveragedSection F (heightProfileWeight d hd (leftRegular q w) χ0 a) φ a g := by
  let f : standardInfiniteCompact F n → ℂ := fun κ =>
    heightProfileWeight d hd (leftRegular q w) χ0 a g κ * φ (g * AdelicGL.ofInfinite F n κ.val * a)
  calc compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a
        (g * AdelicGL.ofInfinite F n q.val) = ∫ κ, f (q * κ) ∂(μK n) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
        change w κ * χ0 (cuspidalDatumHeightShift d hd a
            (g * AdelicGL.ofInfinite F n q.val * AdelicGL.ofInfinite F n κ.val)) *
            φ (g * AdelicGL.ofInfinite F n q.val * AdelicGL.ofInfinite F n κ.val * a) =
          w (q⁻¹ * (q * κ)) * χ0 (cuspidalDatumHeightShift d hd a
            (g * AdelicGL.ofInfinite F n (q * κ).val)) *
            φ (g * AdelicGL.ofInfinite F n (q * κ).val * a)
        rw [inv_mul_cancel_left, Subgroup.coe_mul, map_mul, mul_assoc g]
    _ = ∫ κ, f κ ∂(μK n) := integral_mul_left_eq_self f q
    _ = _ := rfl

/-- **Right `K`-finiteness of the average.** The right translates of the average by the
standard maximal compact subgroup span a finite-dimensional space. -/
theorem finiteDimensional_span_compactAveragedSection_translates {φ : AdelicGL F n → ℂ}
    (hφ : Continuous φ) (J : OpenSubgroup (FiniteAdelicGL F n))
    (hJ : ∀ (j : J) (g : AdelicGL F n), φ (g * AdelicGL.ofFinite F n j.val) = φ g)
    {w : C(standardInfiniteCompact F n, ℂ)}
    (hw : w ∈ (finiteWeights : StarSubalgebra ℂ C(standardInfiniteCompact F n, ℂ)))
    {χ0 : (Fin k → ℝ) → ℂ} (hχ0 : Continuous χ0) (a : AdelicGL F n) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun q : standardCompact F n =>
      fun g => compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a (g * q.val))) := by
  classical
  let L := averagedSectionLinear d hd hφ hχ0 a
  let W := Langlands.FiniteVectors.orbitSpan (leftRegular (K := standardInfiniteCompact F n)) w
  have hWfin : FiniteDimensional ℂ W := hw
  let J'' := averagedStabilizer a J
  obtain ⟨T, hT⟩ := (FiniteAdelicGL.isCompact_standardIntegral F n).elim_finite_subcover
    (fun t : FiniteAdelicGL F n => {x : FiniteAdelicGL F n | t⁻¹ * x ∈ J''})
    (fun t => J''.isOpen.preimage (continuous_const.mul continuous_id))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, by simp only [Set.mem_ofPred_eq, inv_mul_cancel]; exact one_mem _⟩)
  let Lt : FiniteAdelicGL F n → C(standardInfiniteCompact F n, ℂ) →ₗ[ℂ] (AdelicGL F n → ℂ) :=
    fun t => (LinearMap.funLeft ℂ ℂ (fun g : AdelicGL F n => g * AdelicGL.ofFinite F n t)).comp L
  let V : Submodule ℂ (AdelicGL F n → ℂ) := T.sup fun t => W.map (Lt t)
  have hV : FiniteDimensional ℂ V := Submodule.finiteDimensional_finset_sup _ _
  suffices hle : Submodule.span ℂ (Set.range fun q : standardCompact F n =>
      fun g => compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a (g * q.val)) ≤ V from
    Submodule.finiteDimensional_of_le hle
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q, rfl⟩
  have hq := (mem_standardCompact_iff F n q.val).mp q.property
  let qi : standardInfiniteCompact F n := ⟨AdelicGL.infinite F n q.val, hq.1⟩
  obtain ⟨t, htT, ht⟩ : ∃ t ∈ T, t⁻¹ * AdelicGL.finite F n q.val ∈ J'' := by
    simpa only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] using hT hq.2
  have hqdec : q.val = AdelicGL.ofFinite F n t *
      AdelicGL.ofFinite F n (t⁻¹ * AdelicGL.finite F n q.val) * AdelicGL.ofInfinite F n qi.val := by
    rw [← map_mul, mul_inv_cancel_left]
    conv_lhs => rw [← AdelicGL.pair_projections F n q.val]
    simp only [qi, AdelicGL.ofFinite_eq_pair, AdelicGL.ofInfinite_eq_pair, AdelicGL.pair_mul,
      one_mul, mul_one]
  have heq : (fun g => compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a
      (g * q.val)) = Lt t (leftRegular qi w) := by
    funext g
    rw [hqdec, ← mul_assoc, ← mul_assoc, compactAveragedSection_mul_ofInfinite,
      compactAveragedSection_mul_ofFinite d hd φ J hJ _ χ0 a ⟨_, ht⟩]
    rfl
  show (fun g => compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a (g * q.val)) ∈ V
  rw [heq]
  exact Finset.le_sup (f := fun t => W.map (Lt t)) htT
    (Submodule.mem_map_of_mem (Langlands.FiniteVectors.action_mem_orbitSpan _ qi w))

end Finite

section Assembly

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin k → ℕ) (hd : ∑ j, (d j + 1) = n) (S : ∀ j, CuspidalOperatorRealization F (d j))

/-- **Compact averages of translated sections are sections.** Let the realizations `S j` be
trivial on the split centres, `φ` a section of the cuspidal datum, `w` a weight on the
archimedean standard compact subgroup whose left translates span a finite-dimensional space,
`χ0` a smooth function on `ℝ^k` and `a` an adelic point. Then
`g ↦ ∫ w(κ) χ0(pr H(g κ a) - pr H(g κ)) φ(g κ a) dκ` is a section of the cuspidal datum. -/
def CompactAveragedHeightSectionStatement : Prop :=
  (∀ j, CuspidalPairPoles.IsTrivialOnSplitCentre (S j)) →
  ∀ (φ : AdelicGL F n → ℂ), IsCuspidalDatumSection d hd S φ →
  ∀ (w : C(standardInfiniteCompact F n, ℂ)),
    w ∈ (finiteWeights : StarSubalgebra ℂ C(standardInfiniteCompact F n, ℂ)) →
  ∀ (χ0 : (Fin k → ℝ) → ℂ), ContDiff ℝ (⊤ : ℕ∞) χ0 → ∀ a : AdelicGL F n,
    IsCuspidalDatumSection d hd S
      (compactAveragedSection F (heightProfileWeight d hd w χ0 a) φ a)

theorem compactAveragedHeightSection : CompactAveragedHeightSectionStatement F d hd S := by
  intro hS φ hφ w hw χ0 hχ0 a
  have hφ1 := hφ.1
  obtain ⟨J, hJ⟩ := hφ.2.1
  have hφc : Continuous φ := continuous_of_smooth_slices φ hφ1 J hJ
  have hχ0c : Continuous χ0 := hχ0.continuous
  have h1 := compactAveragedSection_slice_mem_smoothFunctions d hd φ hφ1 w χ0 hχ0 a
  have h2 := compactAveragedSection_mul_ofFinite d hd φ J hJ w χ0 a
  have hΘc := continuous_of_smooth_slices _ h1 _ h2
  have h3 := finiteDimensional_span_compactAveragedSection_translates d hd hφc J hJ hw hχ0c a
  have hint : ∀ g, Integrable (heightProfileWeight d hd w χ0 a g) (μK n) := fun g =>
    (w.continuous.mul (hχ0c.comp ((continuous_cuspidalDatumHeightShift d hd a).comp
      (continuous_const.mul ((AdelicGL.ofInfinite F n).continuous.comp
        continuous_subtype_val))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hωP : ∀ p ∈ (cuspidalDatumShape d hd).parabolic (Adeles F), ∀ g κ,
      heightProfileWeight d hd w χ0 a (p * g) κ = heightProfileWeight d hd w χ0 a g κ := by
    intro p hp g κ
    change w κ * χ0 (cuspidalDatumHeightShift d hd a (p * g * AdelicGL.ofInfinite F n κ.val)) =
      w κ * χ0 (cuspidalDatumHeightShift d hd a (g * AdelicGL.ofInfinite F n κ.val))
    rw [mul_assoc, show p = (⟨p, hp⟩ : Full F (cuspidalDatumShape d hd)).val from rfl,
      cuspidalDatumHeightShift_parabolic_mul]
  obtain ⟨h4, h5⟩ := compactAveragedSectionSlices F d hd S hS φ
    (heightProfileWeight d hd w χ0 a) a hφ hφc hint hωP hΘc h3
  exact ⟨h1, ⟨_, h2⟩, h3, h4, h5⟩

end Assembly

end Langlands.Automorphic.DiscreteHeckeIsolation
