import Langlands.Global.Factors.CuspidalPairTwistedSections
import Langlands.Automorphic.GeneralLinearCuspidalDatumAveragedSection
import Langlands.Automorphic.GeneralLinearCuspidalDatumBandFiniteness

/-! # Pointwise approximation of averaged translated packets by finite sums of packets

At a norm-one point `g`, the compact average `∫ w(κ) Π(φ, h₀)(g κ a) dκ` of a translated
pseudo-Eisenstein packet differs from the finite sum `∑_y Π(Θ_y, χ_y)(g)` of the packets of the
averaged sections `Θ_y` (with profiles `h₀(y + ·)` of the height increment) by at most `ε` times
an absolute majorant, as soon as `h₀(x + c) - ∑_y χ_y(x) h₀(y + c)` is bounded by `ε 1_{K₀}(x)`
for all increments `c` of the height. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicBlockParabolic
  Langlands.Global.AdelicBlockDeterminantCharacter Langlands.Global.PrimitiveAdelicHeight
  Langlands.Global.AdelicBlockScalarSections Langlands.CompactRepresentativeWeights

attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace

private local instance packetApproxGLAffine (F : Type) [Field F] (n : ℕ) :
    AlgebraicGeometry.IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n)
      (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) _

private local instance packetApproxGLFiniteType (F : Type) [Field F] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n)
      (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin n)).smooth
  inferInstance

local notation "μK" s => Langlands.Analysis.compactProbabilityHaar (standardInfiniteCompact _ s)

variable {F : Type} [Field F] [NumberField F] {n k : ℕ} (d : Fin k → ℕ)
  (hd : ∑ j, (d j + 1) = n)

local notation "pr" => cuspidalDatumCentreProjection d
local notation "H" => cuspidalDatumHeight d hd

/-- The projected height of `x κ a` is that of `x` plus the increment at `x κ`. -/
theorem centreProjection_height_mul_ofInfinite_mul (a x : AdelicGL F n)
    (κ : standardInfiniteCompact F n) :
    pr (H (x * AdelicGL.ofInfinite F n κ.val * a)) =
      pr (H x) + cuspidalDatumHeightShift d hd a (x * AdelicGL.ofInfinite F n κ.val) := by
  unfold cuspidalDatumHeightShift
  rw [cuspidalDatumHeight_mul_standardCompact d hd _ _ (Langlands.Global.AdelicBlockScalarSections.ofInfinite_mem_standardCompact F κ)]
  abel

theorem continuous_centreProjection_height :
    Continuous fun y : AdelicGL F n => pr (H y) := by
  have hP : Continuous (cuspidalDatumCentreProjection d : (Fin k → ℝ) → Fin k → ℝ) := by
    unfold cuspidalDatumCentreProjection
    fun_prop
  exact hP.comp (continuous_cuspidalDatumHeight d hd)

set_option maxHeartbeats 1000000 in
/-- **Pointwise approximation of averaged translated packets.** Let `‖c_a‖ ≤ C` and let the
profiles `χ_y` approximate `h₀(x + c)` by `∑_y χ_y(x) h₀(y + c)` within `ε 1_{K₀}(x)` for all
`‖c‖ ≤ C`. At a norm-one point `g`, the compact average of the translated packet of `(φ, h₀)`
differs from `∑_y Π(Θ_y, χ_y)(g)` by at most `ε` times
`∑_c ∫ |w(κ)| 1_{K₀}(pr H(c g)) |φ(c g κ a)| dκ`. -/
theorem enorm_averagedPacket_sub_le (hn : 0 < n) {φ : AdelicGL F n → ℂ} (hφ : Continuous φ)
    {h₀ : (Fin k → ℝ) → ℂ} (hh₀ : Continuous h₀) (hs₀ : HasCompactSupport h₀)
    (w : C(standardInfiniteCompact F n, ℂ)) (a : AdelicGL F n) {C ε : ℝ}
    (hC : ∀ g, ‖cuspidalDatumHeightShift d hd a g‖ ≤ C)
    (s : Finset (Fin k → ℝ)) (χ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ)
    (hχs : ∀ y ∈ s, HasCompactSupport (χ y))
    (K₀ : Set (Fin k → ℝ))
    (happrox : ∀ x c : Fin k → ℝ, ‖c‖ ≤ C →
      ‖h₀ (x + c) - ∑ y ∈ s, (χ y x : ℂ) * h₀ (y + c)‖ ≤ ε * K₀.indicator 1 x)
    (g : AdelicGL F n)
    (hg : (GeneralLinearGroupPoints.adelicHomeomorph F n).symm g ∈
      AdelicGroupPoints.normOneSubgroup F
        (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F))) :
    ‖(∫ κ, w κ * cuspidalDatumPacket d hd φ h₀ (g * AdelicGL.ofInfinite F n κ.val * a) ∂(μK n)) -
        ∑ y ∈ s, cuspidalDatumPacket d hd
          (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
          (fun x => (χ y x : ℂ)) g‖ₑ ≤
      ENNReal.ofReal ε * ∑' c : Quotient (QuotientGroup.rightRel
          ((cuspidalDatumShape d hd).parabolic F)),
        ∫⁻ κ, ‖w κ‖ₑ * K₀.indicator (fun _ => (1 : ℝ≥0∞))
          (pr (H (AdelicGL.rational F n (Quotient.out c) * g))) *
          ‖φ (AdelicGL.rational F n (Quotient.out c) * g * AdelicGL.ofInfinite F n κ.val * a)‖ₑ
          ∂(μK n) := by
  classical
  set E₂ : Set (Fin k → ℝ) :=
    (tsupport h₀ + Metric.closedBall (0 : Fin k → ℝ) C) ∪ ⋃ y ∈ s, tsupport (χ y) with hE₂def
  have hE₂ : IsCompact E₂ :=
    (hs₀.isCompact.add (isCompact_closedBall 0 C)).union
      (s.isCompact_biUnion fun y hy => hχs y hy)
  have hT := finite_cosets_cuspidalDatumCentreProjection F d hd hn hE₂ g hg
  set T := hT.toFinset with hTdef
  let x : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) →
      AdelicGL F n := fun c => AdelicGL.rational F n (Quotient.out c) * g
  let pt : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) →
      standardInfiniteCompact F n → AdelicGL F n :=
    fun c κ => x c * AdelicGL.ofInfinite F n κ.val * a
  let inc : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) →
      standardInfiniteCompact F n → Fin k → ℝ :=
    fun c κ => cuspidalDatumHeightShift d hd a (x c * AdelicGL.ofInfinite F n κ.val)
  have hpt (c) (κ : standardInfiniteCompact F n) : pr (H (pt c κ)) = pr (H (x c)) + inc c κ :=
    centreProjection_height_mul_ofInfinite_mul d hd a (x c) κ
  have hcont_pt (c) : Continuous (pt c) :=
    (continuous_const.mul ((AdelicGL.ofInfinite F n).continuous.comp
      continuous_subtype_val)).mul continuous_const
  have hcont_inc (c) : Continuous (inc c) :=
    (continuous_cuspidalDatumHeightShift d hd a).comp
      (continuous_const.mul ((AdelicGL.ofInfinite F n).continuous.comp continuous_subtype_val))
  have hint {f : standardInfiniteCompact F n → ℂ} (hf : Continuous f) : Integrable f (μK n) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- vanishing outside `T`
  have hh0 (c) (hc : c ∉ T) (κ : standardInfiniteCompact F n) : h₀ (pr (H (pt c κ))) = 0 := by
    by_contra hne
    apply hc
    rw [hTdef, hT.mem_toFinset]
    left
    rw [hpt] at hne
    refine ⟨_, subset_tsupport _ hne, -inc c κ, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hC _
    · show pr (H (x c)) + inc c κ + -inc c κ = pr (H (x c))
      abel
  have hχ0 (c) (hc : c ∉ T) (y) (hy : y ∈ s) : χ y (pr (H (x c))) = 0 := by
    by_contra hne
    apply hc
    rw [hTdef, hT.mem_toFinset]
    right
    exact mem_iUnion₂.mpr ⟨y, hy, subset_tsupport _ hne⟩
  -- the averaged packet as a finite sum
  have hpacket (κ : standardInfiniteCompact F n) :
      cuspidalDatumPacket d hd φ h₀ (g * AdelicGL.ofInfinite F n κ.val * a) =
        ∑ c ∈ T, h₀ (pr (H (pt c κ))) * φ (pt c κ) := by
    change (∑' c, h₀ (pr (H (AdelicGL.rational F n (Quotient.out c) *
        (g * AdelicGL.ofInfinite F n κ.val * a)))) *
        φ (AdelicGL.rational F n (Quotient.out c) * (g * AdelicGL.ofInfinite F n κ.val * a))) = _
    have hre (c : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F))) :
        AdelicGL.rational F n (Quotient.out c) * (g * AdelicGL.ofInfinite F n κ.val * a) =
          pt c κ := by
      simp only [pt, x, mul_assoc]
    simp_rw [hre]
    exact tsum_eq_sum fun c hc => by rw [hh0 c hc κ, zero_mul]
  have hPy (y) (hy : y ∈ s) :
      cuspidalDatumPacket d hd
          (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
          (fun x => (χ y x : ℂ)) g =
        ∑ c ∈ T, (χ y (pr (H (x c))) : ℂ) *
          ∫ κ, w κ * h₀ (y + inc c κ) * φ (pt c κ) ∂(μK n) := by
    change (∑' c, (χ y (pr (H (x c))) : ℂ) *
      compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a (x c)) = _
    exact tsum_eq_sum fun c hc => by rw [hχ0 c hc y hy, Complex.ofReal_zero, zero_mul]
  -- integrands
  let A : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) →
      standardInfiniteCompact F n → ℂ :=
    fun c κ => w κ * (h₀ (pr (H (x c)) + inc c κ) * φ (pt c κ))
  let Bf : Quotient (QuotientGroup.rightRel ((cuspidalDatumShape d hd).parabolic F)) →
      standardInfiniteCompact F n → ℂ :=
    fun c κ => w κ * ((∑ y ∈ s, (χ y (pr (H (x c))) : ℂ) * h₀ (y + inc c κ)) * φ (pt c κ))
  have hAc (c) : Continuous (A c) :=
    w.continuous.mul ((hh₀.comp (continuous_const.add (hcont_inc c))).mul (hφ.comp (hcont_pt c)))
  have hBc (c) : Continuous (Bf c) :=
    w.continuous.mul ((continuous_finsetSum _ fun y _ => continuous_const.mul
      (hh₀.comp (continuous_const.add (hcont_inc c)))).mul (hφ.comp (hcont_pt c)))
  have hE1 : (∫ κ, w κ * cuspidalDatumPacket d hd φ h₀ (g * AdelicGL.ofInfinite F n κ.val * a)
      ∂(μK n)) = ∑ c ∈ T, ∫ κ, A c κ ∂(μK n) := by
    rw [← integral_finsetSum T fun c _ => hint (hAc c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    change w κ * cuspidalDatumPacket d hd φ h₀ (g * AdelicGL.ofInfinite F n κ.val * a) =
      ∑ c ∈ T, w κ * (h₀ (pr (H (x c)) + inc c κ) * φ (pt c κ))
    rw [hpacket, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpt]
  have hE2 : (∑ y ∈ s, cuspidalDatumPacket d hd
      (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
      (fun x => (χ y x : ℂ)) g) = ∑ c ∈ T, ∫ κ, Bf c κ ∂(μK n) := by
    rw [Finset.sum_congr rfl hPy, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hInt (y : Fin k → ℝ) : Integrable (fun κ => (χ y (pr (H (x c))) : ℂ) *
        (w κ * h₀ (y + inc c κ) * φ (pt c κ))) (μK n) :=
      hint (continuous_const.mul ((w.continuous.mul
        (hh₀.comp (continuous_const.add (hcont_inc c)))).mul (hφ.comp (hcont_pt c))))
    rw [Finset.sum_congr rfl fun y _ => (integral_const_mul _ _).symm,
      ← integral_finsetSum s fun y _ => hInt y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun κ => ?_)
    change ∑ y ∈ s, (χ y (pr (H (x c))) : ℂ) * (w κ * h₀ (y + inc c κ) * φ (pt c κ)) =
      w κ * ((∑ y ∈ s, (χ y (pr (H (x c))) : ℂ) * h₀ (y + inc c κ)) * φ (pt c κ))
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hE1, hE2, ← Finset.sum_sub_distrib]
  have hsub (c) : (∫ κ, A c κ ∂(μK n)) - ∫ κ, Bf c κ ∂(μK n) =
      ∫ κ, (A c κ - Bf c κ) ∂(μK n) := (integral_sub (hint (hAc c)) (hint (hBc c))).symm
  rw [Finset.sum_congr rfl fun c _ => hsub c]
  have hpoint (c) (κ : standardInfiniteCompact F n) : ‖A c κ - Bf c κ‖ₑ ≤
      ENNReal.ofReal ε * (‖w κ‖ₑ * K₀.indicator (fun _ => (1 : ℝ≥0∞)) (pr (H (x c))) *
        ‖φ (pt c κ)‖ₑ) := by
    have hdiff : A c κ - Bf c κ = w κ * ((h₀ (pr (H (x c)) + inc c κ) -
        ∑ y ∈ s, (χ y (pr (H (x c))) : ℂ) * h₀ (y + inc c κ)) * φ (pt c κ)) := by
      simp only [A, Bf]
      ring
    have happ := happrox (pr (H (x c))) (inc c κ) (hC _)
    rw [hdiff, enorm_mul, enorm_mul]
    have h1 : ‖h₀ (pr (H (x c)) + inc c κ) -
        ∑ y ∈ s, (χ y (pr (H (x c))) : ℂ) * h₀ (y + inc c κ)‖ₑ ≤
        ENNReal.ofReal ε * K₀.indicator (fun _ => (1 : ℝ≥0∞)) (pr (H (x c))) := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal happ).trans ?_
      by_cases hK : pr (H (x c)) ∈ K₀
      · simp [indicator_of_mem hK]
      · simp [indicator_of_notMem hK]
    calc ‖w κ‖ₑ * (‖h₀ (pr (H (x c)) + inc c κ) -
          ∑ y ∈ s, (χ y (pr (H (x c))) : ℂ) * h₀ (y + inc c κ)‖ₑ * ‖φ (pt c κ)‖ₑ)
        ≤ ‖w κ‖ₑ * ((ENNReal.ofReal ε * K₀.indicator (fun _ => (1 : ℝ≥0∞)) (pr (H (x c)))) *
          ‖φ (pt c κ)‖ₑ) := by gcongr
      _ = _ := by ring
  calc ‖∑ c ∈ T, ∫ κ, (A c κ - Bf c κ) ∂(μK n)‖ₑ
      ≤ ∑ c ∈ T, ‖∫ κ, (A c κ - Bf c κ) ∂(μK n)‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ c ∈ T, ∫⁻ κ, ‖A c κ - Bf c κ‖ₑ ∂(μK n) :=
      Finset.sum_le_sum fun c _ => enorm_integral_le_lintegral_enorm _
    _ ≤ ∑ c ∈ T, ∫⁻ κ, ENNReal.ofReal ε * (‖w κ‖ₑ *
          K₀.indicator (fun _ => (1 : ℝ≥0∞)) (pr (H (x c))) * ‖φ (pt c κ)‖ₑ) ∂(μK n) :=
      Finset.sum_le_sum fun c _ => lintegral_mono fun κ => hpoint c κ
    _ = ENNReal.ofReal ε * ∑ c ∈ T, ∫⁻ κ, ‖w κ‖ₑ *
          K₀.indicator (fun _ => (1 : ℝ≥0∞)) (pr (H (x c))) * ‖φ (pt c κ)‖ₑ ∂(μK n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      gcongr
      exact ENNReal.sum_le_tsum T

variable (F) in
/-- **Pointwise approximation of averaged translated packets (statement).** For `n > 0`, a
continuous `φ`, a continuous compactly supported profile `h₀`, a compact weight `w`, an adelic
point `a` with `‖c_a‖ ≤ C`, and profiles `χ_y` (`y ∈ s`) with compact supports such that
`‖h₀(x + c) - ∑_y χ_y(x) h₀(y + c)‖ ≤ ε 1_{K₀}(x)` for `‖c‖ ≤ C`, at every norm-one point `g`
the compact average of the translated packet of `(φ, h₀)` differs from the sum over `y` of the
packets of the averaged sections `Θ_y` with profiles `χ_y` by at most
`ε ∑_c ∫ |w(κ)| 1_{K₀}(pr H(c g)) |φ(c g κ a)| dκ`. -/
def AveragedPacketPointwiseApproximationStatement : Prop :=
  0 < n → ∀ (φ : AdelicGL F n → ℂ), Continuous φ →
  ∀ (h₀ : (Fin k → ℝ) → ℂ), Continuous h₀ → HasCompactSupport h₀ →
  ∀ (w : C(standardInfiniteCompact F n, ℂ)) (a : AdelicGL F n) (C ε : ℝ),
    (∀ g, ‖cuspidalDatumHeightShift d hd a g‖ ≤ C) →
  ∀ (s : Finset (Fin k → ℝ)) (χ : (Fin k → ℝ) → (Fin k → ℝ) → ℝ),
    (∀ y ∈ s, HasCompactSupport (χ y)) → ∀ K₀ : Set (Fin k → ℝ),
    (∀ x c : Fin k → ℝ, ‖c‖ ≤ C →
      ‖h₀ (x + c) - ∑ y ∈ s, (χ y x : ℂ) * h₀ (y + c)‖ ≤ ε * K₀.indicator 1 x) →
  ∀ g : AdelicGL F n, (GeneralLinearGroupPoints.adelicHomeomorph F n).symm g ∈
      AdelicGroupPoints.normOneSubgroup F
        (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)) →
    ‖(∫ κ, w κ * cuspidalDatumPacket d hd φ h₀ (g * AdelicGL.ofInfinite F n κ.val * a) ∂(μK n)) -
        ∑ y ∈ s, cuspidalDatumPacket d hd
          (compactAveragedSection F (heightProfileWeight d hd w (fun z => h₀ (y + z)) a) φ a)
          (fun x => (χ y x : ℂ)) g‖ₑ ≤
      ENNReal.ofReal ε * ∑' c : Quotient (QuotientGroup.rightRel
          ((cuspidalDatumShape d hd).parabolic F)),
        ∫⁻ κ, ‖w κ‖ₑ * K₀.indicator (fun _ => (1 : ℝ≥0∞))
          (pr (H (AdelicGL.rational F n (Quotient.out c) * g))) *
          ‖φ (AdelicGL.rational F n (Quotient.out c) * g * AdelicGL.ofInfinite F n κ.val * a)‖ₑ
          ∂(μK n)

theorem averagedPacketPointwiseApproximation :
    AveragedPacketPointwiseApproximationStatement F d hd :=
  fun hn _ hφ _ hh₀ hs₀ w a _ _ hC s χ hχs K₀ happrox g hg =>
    enorm_averagedPacket_sub_le d hd hn hφ hh₀ hs₀ w a hC s χ hχs K₀ happrox g hg

end Langlands.Automorphic.DiscreteHeckeIsolation
