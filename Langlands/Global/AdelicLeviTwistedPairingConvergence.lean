import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConvergenceStatement
import Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableReduction
import Langlands.Global.AdelicTwistedPairingConvergence
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.LeftCosetCompactFactorUnfolding
import Langlands.Global.AdelicStandardParabolicIwasawa

/-! # Common convergence of the twisted Levi integrals of truncated automorphic forms

This module proves `LeviTwistedTruncatedInnerProductCommonConvergenceStatement` from the rapid
decay of relative truncations (`RelativeTruncationRapidDecayStatement`): for standard parabolic
subgroups `R ⊆ Q`, automorphic forms `φ`, `ψ ∈ 𝒜_Q` and `T` beyond the rapid-decay threshold, the
integrand
`β(y(m)) m^{-(x + x̄')} Λ^{T,R}φ(m k) conj(Λ^{T,R}ψ(m k)) e^{⟨ω, H_R(m) − H_Q(m)⟩} τ_R^Q(H_0(m) − T)`
of the `R`-term of the weighted adelic Levi integral `leviTwistedTruncatedInnerProduct` is integrable on
`K × (R ∩ M_Q)(F) \ M_Q(𝔸)` as soon as `Re ⟨ω, α^∨⟩ < −C` for every simple root `α`, with `C`
depending on `φ`, `ψ`.

Lapid 2011 gives the norm-one convergence criterion in §5.2 (p.320) and uses the `K`-average
on the norm-one Levi in §7 (p.324). The estimate here uses the rapid decay of the relative
truncations on Levi Siegel charts and compact support in the split direction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

set_option autoImplicit false

/-! ### Sets with disjoint translates and fundamental domains -/

namespace Langlands.Global.LeftCosetSpace

/-- Let `Γ` be a discrete subgroup of `H`, `μ` a left invariant measure, `t` a measurable set no
two distinct points of which are `Γ`-translates of each other, and `g ≥ 0` a left `Γ`-invariant
function. Then the integral of `g` over `t` is at most its integral over the chosen fundamental
domain of `Γ`. -/
theorem setLIntegral_le_setLIntegral_fundamentalDomain {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Γ : Subgroup H) (hΓ : IsDiscrete (Γ : Set H)) (μ₀ : Measure H) [μ₀.IsMulLeftInvariant]
    {t : Set H} (ht : MeasurableSet t) (hdisj : ∀ g₀ : Γ, ∀ x ∈ t, (g₀ : H) * x ∈ t → g₀ = 1)
    {g : H → ℝ≥0∞} (hinv : ∀ (g₀ : Γ) (x : H), g ((g₀ : H) * x) = g x) :
    ∫⁻ x in t, g x ∂μ₀ ≤ ∫⁻ x in fundamentalDomain Γ hΓ, g x ∂μ₀ := by
  have := countable_of_isDiscrete Γ hΓ
  have hs := isFundamentalDomain Γ hΓ μ₀
  have hsm := measurableSet_fundamentalDomain Γ hΓ
  have hpd : Pairwise (Function.onFun Disjoint fun g₀ : Γ => g₀ • t ∩ fundamentalDomain Γ hΓ) := by
    intro c₁ c₂ hne
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
    obtain ⟨y₁, hy₁, rfl⟩ := hx₁.1
    obtain ⟨y₂, hy₂, h⟩ := hx₂.1
    have h' : (c₂ : H) * y₂ = (c₁ : H) * y₁ := h
    have h2 : ((c₂⁻¹ * c₁ : Γ) : H) * y₁ = y₂ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← h', inv_mul_cancel_left]
    have h1 := hdisj (c₂⁻¹ * c₁) y₁ hy₁ (h2 ▸ hy₂)
    exact (inv_mul_eq_one.mp h1).symm
  calc ∫⁻ x in t, g x ∂μ₀
      = ∑' g₀ : Γ, ∫⁻ x in g₀ • t ∩ fundamentalDomain Γ hΓ, g (g₀⁻¹ • x) ∂μ₀ :=
        hs.setLIntegral_eq_tsum' g t
    _ = ∑' g₀ : Γ, ∫⁻ x in g₀ • t ∩ fundamentalDomain Γ hΓ, g x ∂μ₀ :=
        tsum_congr fun g₀ => lintegral_congr fun x => hinv g₀⁻¹ x
    _ = ∫⁻ x in ⋃ g₀ : Γ, (g₀ • t ∩ fundamentalDomain Γ hΓ), g x ∂μ₀ :=
        (lintegral_iUnion (fun g₀ => (ht.const_smul g₀).inter hsm) hpd g).symm
    _ ≤ ∫⁻ x in fundamentalDomain Γ hΓ, g x ∂μ₀ :=
        lintegral_mono_set (Set.iUnion_subset fun g₀ => Set.inter_subset_right)

end Langlands.Global.LeftCosetSpace

/-! ### Integration over a quotient of `M(𝔸) = A_M × M(𝔸)¹` -/

namespace Langlands.Global.InducedInnerProductIntegrable

open Langlands.GroupScheme AdelicGroupPoints PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ M)
  (hi : Function.Injective (characterRestrict a)) [(characterRestrict a).range.FiniteIndex]
  (I : Type) [Fintype I] (eA : A.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral a)

/-- **Integration over a discrete quotient of `M(𝔸)` in the coordinates `M(𝔸) = A_M × M(𝔸)¹`.**
Let `Γ` be a discrete subgroup of `M(𝔸)` and `Γ'` a discrete subgroup of `M(𝔸)¹` contained in
`Γ`. For a measurable function `H_f ≥ 0` on `M(𝔸)` that is left invariant under `Γ'`, the integral
of `H_f` over the chosen fundamental domain of `Γ` in `M(𝔸)` is at most the iterated integral, over
the positive points `b` of the central split torus `A_M` and over the chosen fundamental domain of
`Γ'` in `M(𝔸)¹`, of `H_f(b n)`, up to the ratio of the Haar measures. -/
theorem setLIntegral_fundamentalDomain_le_positive_normOne
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (Γ' : Subgroup (normOneSubgroup F M)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F M)))
    (hle : ∀ g₀ ∈ Γ', ((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) ∈ Γ)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
    {Hf : AdelicGroupPoints F M → ℝ≥0∞} (hH : Measurable Hf)
    (hinv : ∀ g₀ ∈ Γ', ∀ m, Hf (((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) * m) = Hf m) :
    ∫⁻ m in LeftCosetSpace.fundamentalDomain Γ hΓ, Hf m ∂μM ≤
      (Measure.haarScalarFactor μM Measure.haar : ℝ≥0∞) *
        ∫⁻ b, ∫⁻ n in LeftCosetSpace.fundamentalDomain Γ' hΓ',
          Hf (positivePointMap F M A a b * (n : AdelicGroupPoints F M)) ∂Measure.haar
          ∂normalizedPositiveHaarMeasure F M A a hi I eA hc := by
  set s := LeftCosetSpace.fundamentalDomain Γ hΓ
  have hs : MeasurableSet s := LeftCosetSpace.measurableSet_fundamentalDomain _ _
  have h1 : ∫⁻ m in s, Hf m ∂μM = (Measure.haarScalarFactor μM Measure.haar : ℝ≥0∞) *
      ∫⁻ m in s, Hf m ∂(Measure.haar : Measure (AdelicGroupPoints F M)) := by
    conv_lhs => rw [Measure.isMulLeftInvariant_eq_smul μM Measure.haar]
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have h2 : ∫⁻ m in s, Hf m ∂(Measure.haar : Measure (AdelicGroupPoints F M)) =
      ∫⁻ z : intrinsicSubgroup F A × normOneSubgroup F M,
        s.indicator Hf (positivePointMap F M A a z.1 * (z.2 : AdelicGroupPoints F M))
        ∂((normalizedPositiveHaarMeasure F M A a hi I eA hc).prod Measure.haar) := by
    rw [← lintegral_indicator hs, ← map_normalizedPositiveHaarMeasure_prod F M A a hi I eA hc]
    exact lintegral_map_equiv _ (normOneDecomposition F M A a hi I eA).toMeasurableEquiv
  have := normalizedPositiveHaarMeasure_sigmaFinite F M A a hi I eA hc
  have hmeas : Measurable fun z : intrinsicSubgroup F A × normOneSubgroup F M =>
      s.indicator Hf (positivePointMap F M A a z.1 * (z.2 : AdelicGroupPoints F M)) :=
    (hH.indicator hs).comp (((positivePointMap F M A a).continuous.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  rw [h1, h2, lintegral_prod _ hmeas.aemeasurable]
  refine mul_le_mul' le_rfl (lintegral_mono fun b => ?_)
  set t : Set (normOneSubgroup F M) :=
    {n | positivePointMap F M A a b * (n : AdelicGroupPoints F M) ∈ s} with ht
  have htm : MeasurableSet t :=
    hs.preimage ((continuous_const.mul continuous_subtype_val).measurable)
  have hcomm : ∀ x n : AdelicGroupPoints F M, positivePointMap F M A a b * (x * n) =
      x * (positivePointMap F M A a b * n) := fun x n => by
    rw [← mul_assoc, (positivePointMap_commute F M A a hc b x).eq, mul_assoc]
  calc ∫⁻ n, s.indicator Hf (positivePointMap F M A a b * (n : AdelicGroupPoints F M))
        ∂(Measure.haar : Measure (normOneSubgroup F M))
      = ∫⁻ n in t, Hf (positivePointMap F M A a b * (n : AdelicGroupPoints F M))
          ∂Measure.haar := by
        rw [← lintegral_indicator htm]
        refine lintegral_congr fun n => ?_
        by_cases hn : positivePointMap F M A a b * (n : AdelicGroupPoints F M) ∈ s
        · rw [Set.indicator_of_mem hn, Set.indicator_of_mem (show n ∈ t from hn)]
        · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem (show n ∉ t from hn)]
    _ ≤ ∫⁻ n in LeftCosetSpace.fundamentalDomain Γ' hΓ',
          Hf (positivePointMap F M A a b * (n : AdelicGroupPoints F M)) ∂Measure.haar := by
        refine LeftCosetSpace.setLIntegral_le_setLIntegral_fundamentalDomain Γ' hΓ' Measure.haar
          htm (fun g₀ n hn hg₀n => ?_) (fun g₀ n => ?_)
        · have h3 : ((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) *
              (positivePointMap F M A a b * (n : AdelicGroupPoints F M)) ∈ s := by
            rw [← hcomm]
            exact hg₀n
          obtain ⟨_, -, huniq⟩ := LeftCosetSpace.fundamentalDomain_unique Γ hΓ
            (positivePointMap F M A a b * (n : AdelicGroupPoints F M))
          have e1 := huniq ⟨_, hle g₀ g₀.2⟩ h3
          have e2 := huniq 1 (by
            change ((1 : Γ) : AdelicGroupPoints F M) *
              (positivePointMap F M A a b * (n : AdelicGroupPoints F M)) ∈ s
            rw [Subgroup.coe_one, one_mul]; exact hn)
          have h4 : ((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) = 1 :=
            congrArg Subtype.val (e1.trans e2.symm)
          exact Subtype.ext (Subtype.ext h4)
        · change Hf (positivePointMap F M A a b *
            (((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) * n)) = _
          rw [hcomm, hinv g₀ g₀.2]

/-- **Integrability on `X × Γ \ M(𝔸)` from bounds in the coordinates `M(𝔸) = A_M × M(𝔸)¹`.** Let
`κ` be a finite measure on `X`, `Γ` a discrete subgroup of `M(𝔸)`, `Γ'` a discrete subgroup of
`M(𝔸)¹` contained in `Γ`, and `W` a jointly measurable function on `X × M(𝔸)`, left
`Γ`-invariant in the second variable. If the integral of `|W(x, b n)|` over `n` in the chosen
fundamental domain of `Γ'` in `M(𝔸)¹` is at most `B(b)` for all `x` and all positive points `b` of
the central split torus `A_M`, and `B` has finite integral, then `(x, q) ↦ W(x, q.out)` is
integrable on `X × Γ \ M(𝔸)` for the product of `κ` and the quotient of a Haar measure of
`M(𝔸)`. -/
theorem integrable_prod_discreteQuotient_of_positive_normOne {X : Type} [MeasurableSpace X]
    (κ : Measure X) [IsFiniteMeasure κ]
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (Γ' : Subgroup (normOneSubgroup F M)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F M)))
    (hle : ∀ g₀ ∈ Γ', ((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) ∈ Γ)
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure]
    {W : X → AdelicGroupPoints F M → ℂ}
    (hW : Measurable fun z : X × AdelicGroupPoints F M => W z.1 z.2)
    (hinv : ∀ x, ∀ g₀ ∈ Γ, ∀ m, W x (g₀ * m) = W x m)
    (B : intrinsicSubgroup F A → ℝ≥0∞)
    (hB : ∫⁻ b, B b ∂normalizedPositiveHaarMeasure F M A a hi I eA hc < ∞)
    (hbound : ∀ x b, ∫⁻ n in LeftCosetSpace.fundamentalDomain Γ' hΓ',
      ‖W x (positivePointMap F M A a b * (n : AdelicGroupPoints F M))‖ₑ ∂Measure.haar ≤ B b) :
    Integrable (fun z : X × LeftCosetSpace Γ => W z.1 z.2.out)
      (κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
  have hsf : SFinite (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM) := by
    unfold LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  have hmeas : Measurable (fun z : X × LeftCosetSpace Γ => W z.1 z.2.out) :=
    LeftCosetSpace.measurable_out_of_invariant_prod hΓ W hW hinv
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  change ∫⁻ z : X × LeftCosetSpace Γ, ‖W z.1 z.2.out‖ₑ
    ∂(κ.prod (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) < ∞
  rw [lintegral_prod _ hmeas.enorm.aemeasurable]
  have hinner : ∀ x : X, ∫⁻ q, ‖W x q.out‖ₑ ∂(LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM) ≤
      (Measure.haarScalarFactor μM Measure.haar : ℝ≥0∞) *
        ∫⁻ b, B b ∂normalizedPositiveHaarMeasure F M A a hi I eA hc := by
    intro x
    have hWx : Measurable (fun m : AdelicGroupPoints F M => ‖W x m‖ₑ) :=
      (hW.comp (measurable_const.prodMk measurable_id)).enorm
    rw [LeftCosetSpace.lintegral_discreteQuotientMeasure Γ hΓ μM hWx
      (fun g₀ hg₀ m => congrArg _ (hinv x g₀ hg₀ m))]
    refine (setLIntegral_fundamentalDomain_le_positive_normOne a hi I eA hc Γ hΓ Γ' hΓ' hle μM
      hWx (fun g₀ hg₀ m => congrArg _ (hinv x _ (hle g₀ hg₀) m))).trans ?_
    exact mul_le_mul' le_rfl (lintegral_mono (hbound x))
  refine (lintegral_mono hinner).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hB) (measure_lt_top κ _)

end Langlands.Global.InducedInnerProductIntegrable

/-! ### Weighted kernels on `K × Γ \ M(𝔸)` -/

namespace Langlands.Global.InducedInnerProductIntegrable

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G P M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M} {π : P ⟶ M}
  {K : Subgroup (AdelicGroupPoints F G)}
  {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) {β : (Fin n → ℝ) → ℝ}

/-- For a compactly supported weight `β` and a compact subset `K` of `G(𝔸)`, the products `b k`
of the positive points `b` of the split component `A_M` in the closed support of `b ↦ β(y(b))`
with the points `k ∈ K` form a compact subset of `G(𝔸)`. -/
theorem isCompact_image_tsupport_positiveCoordinates_mul (hM : IsConnectedReductive M)
    (ha : IsSplitComponent a) (hA : IsSplitTorus A.toGrp) (hlπ : l ≫ π = 𝟙 M)
    (hβs : HasCompactSupport β) (hKc : IsCompact (K : Set (AdelicGroupPoints F G))) :
    IsCompact (((fun b : intrinsicSubgroup F A =>
        map F M G (l ≫ p) (positivePointMap F M A a b)) ''
      tsupport (fun b : intrinsicSubgroup F A => β (positiveCoordinates a e l b))) *
      (K : Set (AdelicGroupPoints F G))) := by
  obtain ⟨I, hIfin, ⟨eA⟩⟩ := hA
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨hi, hfi⟩ := characterRestriction F M hM A a ha
  have := hfi
  have hcs := hasCompactSupport_positiveCoordinates a hi I eA e l hlπ hβs
  exact (IsCompact.image hcs ((map F M G (l ≫ p)).continuous.comp
    (positivePointMap F M A a).continuous)).mul hKc

/-- **Integrability of a weighted kernel on `K × Γ \ M(𝔸)`.** Let `Γ` be a discrete subgroup of
`M(F)`, `Γ'` a discrete subgroup of `M(𝔸)¹` contained in `Γ`, and `k(z, g)` a jointly measurable
function of `z, g ∈ G(𝔸)` such that `m ↦ k(m, g)` is left `Γ`-invariant on `M(𝔸)` and
`k(b m, g) = k(m, b g)` for the positive points `b` of the split component `A_M`. If the integrals
of `|k(n, b κ)|` over `n` in the chosen fundamental domain of `Γ'` in `M(𝔸)¹` are bounded by a
finite constant for `κ ∈ K` and `b` in the support of `b ↦ β(y(b))`, then for a continuous
compactly supported weight `β` and a parameter `λ` the function
`(κ, m) ↦ β(y(m)) m^λ k(m, κ)` is integrable on `K × Γ \ M(𝔸)` for the product of the Haar
probability of `K` and the quotient of a Haar measure of `M(𝔸)`: in the coordinates `m = b n` it
is `β(y(b)) b^λ k(n, b κ)`, and `b` stays in a compact set. -/
theorem integrable_weightedKernel (hM : IsConnectedReductive M) (ha : IsSplitComponent a)
    (hA : IsSplitTorus A.toGrp) (hlπ : l ≫ π = 𝟙 M)
    (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] (hβc : Continuous β)
    (hβs : HasCompactSupport β) (lam : ComplexCharacterParameter F P)
    (Γ : Subgroup (AdelicGroupPoints F M)) (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M)))
    (hΓ₁ : Γ ≤ rationalSubgroup F M)
    (Γ' : Subgroup (normOneSubgroup F M)) (hΓ' : IsDiscrete (Γ' : Set (normOneSubgroup F M)))
    (hle : ∀ g₀ ∈ Γ', ((g₀ : normOneSubgroup F M) : AdelicGroupPoints F M) ∈ Γ)
    {Ker : AdelicGroupPoints F G → AdelicGroupPoints F G → ℂ}
    (hKm : Measurable fun q : AdelicGroupPoints F G × AdelicGroupPoints F G => Ker q.1 q.2)
    (hKinv : ∀ g₀ ∈ Γ, ∀ m g, Ker (map F M G (l ≫ p) (g₀ * m)) g = Ker (map F M G (l ≫ p) m) g)
    (hKshift : ∀ (b : intrinsicSubgroup F A) (m : AdelicGroupPoints F M)
      (g : AdelicGroupPoints F G),
      Ker (map F M G (l ≫ p) (positivePointMap F M A a b * m)) g =
        Ker (map F M G (l ≫ p) m) (map F M G (l ≫ p) (positivePointMap F M A a b) * g))
    (Cfin : ℝ≥0∞) (hCfin : Cfin < ∞)
    (hKbound : ∀ b : intrinsicSubgroup F A, β (positiveCoordinates a e l b) ≠ 0 → ∀ k : K,
      ∫⁻ n in LeftCosetSpace.fundamentalDomain Γ' hΓ',
        ‖Ker (map F M G (l ≫ p) (n : AdelicGroupPoints F M))
          (map F M G (l ≫ p) (positivePointMap F M A a b) * (k : AdelicGroupPoints F G))‖ₑ
        ∂Measure.haar ≤ Cfin) :
    Integrable (fun z : K × LeftCosetSpace Γ =>
        (β (parameterCoordinates F P e (characterLog F P (map F M P l z.2.out))) : ℂ) *
          parameterPower F P lam (map F M P l z.2.out) *
          Ker (map F P G p (map F M P l z.2.out)) (z.1 : AdelicGroupPoints F G))
      ((compactHaarProbability F G K hKc).prod
        (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
  obtain ⟨I, hIfin, ⟨eA⟩⟩ := hA
  let : Fintype I := Fintype.ofFinite I
  obtain ⟨hi, hfi⟩ := characterRestriction F M hM A a ha
  have := hfi
  have hc : IsCentral a := ha.1.2
  have := normalizedPositiveHaarMeasure_isHaarMeasure F M A a hi I eA hc
  have hcs := hasCompactSupport_positiveCoordinates a hi I eA e l hlπ hβs
  -- the integrand on `K × M(𝔸)`
  let W : K → AdelicGroupPoints F M → ℂ := fun k m =>
    (β (parameterCoordinates F P e (characterLog F P (map F M P l m))) : ℂ) *
      parameterPower F P lam (map F M P l m) *
      Ker (map F M G (l ≫ p) m) (k : AdelicGroupPoints F G)
  have hι : ∀ m : AdelicGroupPoints F M, map F P G p (map F M P l m) = map F M G (l ≫ p) m :=
    fun m => (map_comp_apply l p m).symm
  have hβm : Measurable fun m : AdelicGroupPoints F M =>
      (β (parameterCoordinates F P e (characterLog F P (map F M P l m))) : ℂ) :=
    (Complex.continuous_ofReal.comp (hβc.comp ((continuous_parameterCoordinates e).comp
      ((continuous_characterLog F P).comp (map F M P l).continuous)))).measurable
  have hpm : Measurable fun m : AdelicGroupPoints F M =>
      parameterPower F P lam (map F M P l m) :=
    ((continuous_parameterPower lam).comp (map F M P l).continuous).measurable
  have hWm : Measurable fun z : K × AdelicGroupPoints F M => W z.1 z.2 :=
    ((hβm.comp measurable_snd).mul (hpm.comp measurable_snd)).mul
      (hKm.comp (((map F M G (l ≫ p)).continuous.measurable.comp measurable_snd).prodMk
        (measurable_subtype_coe.comp measurable_fst)))
  have hWinv : ∀ k : K, ∀ g₀ ∈ Γ, ∀ m, W k (g₀ * m) = W k m := by
    intro k g₀ hg₀ m
    have hx1 := rationalSubgroup_le_normOneSubgroup F M (hΓ₁ hg₀)
    simp only [W]
    rw [characterLog_map_mul_left l hx1, parameterPower_map_mul_left _ l hx1, hKinv g₀ hg₀]
  -- the bound in the coordinates `A_M × M(𝔸)¹`
  let βb : intrinsicSubgroup F A → ℂ := fun b =>
    (β (positiveCoordinates a e l b) : ℂ) *
      parameterPower F P lam (map F M P l (positivePointMap F M A a b))
  have hβbc : Continuous βb :=
    (Complex.continuous_ofReal.comp (hβc.comp (continuous_positiveCoordinates a e l))).mul
      ((continuous_parameterPower lam).comp ((map F M P l).continuous.comp
        (positivePointMap F M A a).continuous))
  have hβbs : HasCompactSupport βb :=
    HasCompactSupport.mul_right
      (f := fun b : intrinsicSubgroup F A => (β (positiveCoordinates a e l b) : ℂ))
      (f' := fun b : intrinsicSubgroup F A =>
        parameterPower F P lam (map F M P l (positivePointMap F M A a b)))
      (hcs.comp_left Complex.ofReal_zero)
  have hBint : ∫⁻ b, ‖βb b‖ₑ * Cfin ∂normalizedPositiveHaarMeasure F M A a hi I eA hc < ∞ := by
    rw [lintegral_mul_const' _ _ hCfin.ne]
    exact ENNReal.mul_lt_top (hβbc.integrable_of_hasCompactSupport hβbs).hasFiniteIntegral hCfin
  have hbound : ∀ (k : K) (b : intrinsicSubgroup F A),
      ∫⁻ n₁ in LeftCosetSpace.fundamentalDomain Γ' hΓ',
        ‖W k (positivePointMap F M A a b * (n₁ : AdelicGroupPoints F M))‖ₑ ∂Measure.haar ≤
        ‖βb b‖ₑ * Cfin := by
    intro k b
    have hW' : ∀ n₁ : normOneSubgroup F M,
        ‖W k (positivePointMap F M A a b * (n₁ : AdelicGroupPoints F M))‖ₑ =
        ‖βb b‖ₑ * ‖Ker (map F M G (l ≫ p) (n₁ : AdelicGroupPoints F M))
          (map F M G (l ≫ p) (positivePointMap F M A a b) * (k : AdelicGroupPoints F G))‖ₑ := by
      intro n₁
      have h1 : W k (positivePointMap F M A a b * (n₁ : AdelicGroupPoints F M)) =
          βb b * Ker (map F M G (l ≫ p) (n₁ : AdelicGroupPoints F M))
            (map F M G (l ≫ p) (positivePointMap F M A a b) * (k : AdelicGroupPoints F G)) := by
        simp only [W, βb, positiveCoordinates]
        rw [characterLog_map_mul_right l n₁.2, parameterPower_map_mul_right _ l n₁.2, hKshift]
      rw [h1, enorm_mul]
    rw [lintegral_congr hW', lintegral_const_mul' _ _ enorm_ne_top]
    by_cases hb : β (positiveCoordinates a e l b) = 0
    · have h0 : βb b = 0 := by
        simp only [βb]
        rw [hb, Complex.ofReal_zero, zero_mul]
      rw [h0, enorm_zero, zero_mul, zero_mul]
    · exact mul_le_mul' le_rfl (hKbound b hb k)
  have hint' := integrable_prod_discreteQuotient_of_positive_normOne a hi I eA hc
    (compactHaarProbability F G K hKc) Γ hΓ Γ' hΓ' hle μM hWm hWinv (fun b => ‖βb b‖ₑ * Cfin)
    hBint hbound
  refine hint'.congr (Filter.Eventually.of_forall fun z => ?_)
  change W z.1 z.2.out = _
  simp only [W, hι]

end Langlands.Global.InducedInnerProductIntegrable

/-! ### Lower bounds for relative split coordinates -/

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  ArthurTruncation PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

omit [NumberField F] in
/-- **Relative split coordinates are bounded below by the roots outside the Levi.** There is
`C ≥ 0` such that `y_α ≥ −C M` for all `α` whenever the simple roots outside `Δ_0^P` are at least
`−M` on the relative split vector `∑_α y_α α̌_P`: each coordinate `y_α` is the weight `ϖ_α` of the
vector, `ϖ_α` is a combination of simple roots with nonnegative coefficients, and the simple roots
of `Δ_0^P` vanish on the vector. -/
theorem exists_lower_bound_of_relativeSplitVector :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : fam.relativeSimpleRoots J → ℝ) (M : ℝ), 0 ≤ M →
      (∀ β ∈ simpleRelativeRoots fam.i fam.ν, β ∉ J.val →
        -M ≤ eval fam.T β (fam.relativeSplitVector J y)) →
      ∀ α, -(C * M) ≤ y α := by
  classical
  have : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  have hΘ : ((simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
      Finset (characterLattice fam.T)) : Set (characterLattice fam.T)) ⊆
      simpleRelativeRoots fam.i fam.ν := fun _ h => (mem_simpleFinset _ _).mp h
  have hw : ∀ α : fam.relativeSimpleRoots J,
      ∃ (c : RelativeRoot.indivisibleRoots fam.i → ℝ)
        (s : Finset (RelativeRoot.indivisibleRoots fam.i)),
        (∀ k ∈ s, (k : characterLattice fam.T) ∈ simpleRelativeRoots fam.i fam.ν) ∧
        (∀ k, 0 ≤ c k) ∧
        ∀ Y : V fam.T, fam.weightCoordinate J Y α =
          ∑ k ∈ s, c k * eval fam.T (k : characterLattice fam.T) Y := by
    intro α
    have hα : (α : characterLattice fam.T) ∈ ((simpleFinset fam.ν fam.connectedReductive
        fam.maximalSplit : Finset (characterLattice fam.T)) : Set (characterLattice fam.T)) :=
      (Finset.mem_filter.mp α.property).1
    obtain ⟨c, s, hs, hc, -, hsum⟩ := ArthurRelative.exists_weight_eq_sum_eval
      fam.connectedReductive fam.maximalSplit fam.coroots fam.generic hΘ hα
    exact ⟨c, s, fun k hk => hΘ (hs k hk), hc, fun Y => hsum Y⟩
  choose c s hs hc hsum using hw
  refine ⟨∑ α, ∑ k ∈ s α, c α k,
    Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun k _ => hc α k, ?_⟩
  intro y M hM hb α
  have hk : ∀ k ∈ s α,
      -M ≤ eval fam.T (k : characterLattice fam.T) (fam.relativeSplitVector J y) := by
    intro k hk
    by_cases hkJ : (k : characterLattice fam.T) ∈ J.val
    · rw [fam.eval_relativeSplitVector J hkJ]
      linarith
    · exact hb _ (hs α k hk) hkJ
  have hy : y α = ∑ k ∈ s α, c α k *
      eval fam.T (k : characterLattice fam.T) (fam.relativeSplitVector J y) := by
    rw [← hsum, fam.relativeSplitVector_weight J]
  have h1 : ∑ k ∈ s α, c α k * (-M) ≤ ∑ k ∈ s α, c α k *
      eval fam.T (k : characterLattice fam.T) (fam.relativeSplitVector J y) :=
    Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left (hk k hk') (hc α k)
  have h2 : ∑ k ∈ s α, c α k ≤ ∑ α, ∑ k ∈ s α, c α k :=
    Finset.single_le_sum (f := fun α => ∑ k ∈ s α, c α k)
      (fun α _ => Finset.sum_nonneg fun k _ => hc α k) (Finset.mem_univ α)
  rw [← Finset.sum_mul] at h1
  rw [hy]
  nlinarith [mul_le_mul_of_nonneg_right h2 hM]

/-- **Positive points of the split component are torus points.** The image in `G(𝔸)` of a positive
point `b` of the central split torus `A_P` of the Levi component `M_P` is the image of a point `t`
of the maximal split torus whose logarithm is the functional of a real cocharacter `v ∈ 𝔞_P`. -/
theorem exists_torus_of_positivePointMap (b : intrinsicSubgroup F (fam.A J)) :
    ∃ (t : AdelicGroupPoints F fam.T.toGrp) (v : V fam.T), v ∈ rootAnnihilator fam.T J.1 ∧
      map F (fam.M J) G (fam.l J ≫ fam.p J) (positivePointMap F (fam.M J) (fam.A J) (fam.a J) b) =
        map F fam.T.toGrp G fam.i t ∧
      characterLog F fam.T.toGrp t = cocharacterFunctional v := by
  have hmem : map F (fam.M J) (fam.P J) (fam.l J)
      (positivePointMap F (fam.M J) (fam.A J) (fam.a J) b) ∈ fam.positiveSplitComponent J := by
    refine ⟨b.val, b.property, ?_⟩
    change map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) b.val =
      map F (fam.M J) (fam.P J) (fam.l J) (map F (fam.A J).toGrp (fam.M J) (fam.a J) b.val)
    exact InducedInnerProductIntegrable.map_comp_apply _ _ _
  obtain ⟨t, v, hv, hat, htv⟩ := fam.exists_torus_of_positiveSplitComponent J ⟨_, hmem⟩
  refine ⟨t, v, hv, ?_, htv⟩
  rw [InducedInnerProductIntegrable.map_comp_apply]
  exact hat

omit [NumberField F] in
/-- The Levi component of a standard parabolic subgroup is a retract of it. -/
theorem exists_leviRetraction : ∃ π : fam.P J ⟶ fam.M J, fam.l J ≫ π = 𝟙 (fam.M J) := by
  have := fam.isIso_subgroupMultiplication_levi_radical J
  exact ⟨leviRetraction (fam.l J) (fam.iU J) (fam.isUnipotentRadical J).1.isNormal,
    levi_comp_leviRetraction _ _ _⟩

end Langlands.Global.StandardParabolicFamily

/-! ### The estimate on Siegel charts of the Levi subgroup -/

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces AdelicSiegelFactors
  Langlands.LinearAlgebra.RationalSpan Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))
set_option quotPrecheck false in
local notation "low[" SQ "]" => (𝓕).intrinsicStandardFamily ((𝓕).finsetIndex SQ)
set_option quotPrecheck false in
local notation "L[" SQ "," SR "," h "]" =>
  (𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h
set_option quotPrecheck false in
local notation "ML[" SQ "," SR "," h "]" =>
  (low[SQ]).M ((𝓕).intrinsicStandardIndex ((𝓕).finsetIndex SQ) ((𝓕).finsetIndex SR) h)
set_option quotPrecheck false in
local notation "mL[" SQ "," SR "," h "]" =>
  map F ((low[SQ]).M (L[SQ, SR, h])) M[SQ]
    ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "pp[" SQ "," SR "," h "]" =>
  positivePointMap F ((low[SQ]).M (L[SQ, SR, h])) ((low[SQ]).A (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "B[" SQ "," SR "," h "]" =>
  relativePositiveSubgroup ((low[SQ]).l (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h]))
    ((low[SQ]).a (L[SQ, SR, h]))
set_option quotPrecheck false in
local notation "N[" SQ "," SR "," h "]" =>
  AdelicSubgroupPoints.adelicPoints F M[SQ]
    (SubgroupFunctor.range ((low[SQ]).iU (L[SQ, SR, h]) ≫ (low[SQ]).p (L[SQ, SR, h])))
set_option quotPrecheck false in
local notation "bM[" SQ "," SR "," h "," k "]" =>
  positiveMap F ((low[SQ]).M (L[SQ, SR, h])) (low[SQ]).T ((low[SQ]).torus (L[SQ, SR, h])) _ k

set_option quotPrecheck false in
local notation "pc[" SQ "," SR "," h "," α "]" =>
  ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val
set_option quotPrecheck false in
local notation "sQ[" ω "," SQ "," SR "," h "," α "]" =>
  ((LinearMap.comp ω (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))
    ((low[SQ]).projectedSimpleCoroot (L[SQ, SR, h]) α).val).re

set_option maxHeartbeats 1600000 in
/-- **The Levi pairing on the chart of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.** Let `f₁`, `f₂` be left
invariant under `N_R(𝔸)` with the bounds at translates of positive torus points of
`exists_norm_relativeTruncation_positiveTorusMap_mul_le`. For a compact set `Ω_g ⊆ G(𝔸)`, a
compact set `Ω_M ⊆ M_R(𝔸)`, a chamber threshold `t` and a power `d` there are constants `c_α`,
`r ≥ 0`, `B ≥ 0` such that for every `ω ∈ 𝔞_{0,ℂ}^*` there is `E` with
`|f₁(ι(m) g)| |f₂(ι(m) g)| e^{Re ⟨ω, H_R(m) − H_Q(m)⟩} |τ_R^Q(H_0(m) − T)| ≤
[y(b) > c] B e^E e^{∑_α (s_α y_α(b) + r |y_α(b)|)} δ(x) σ(x)^{-d}`
at the chart points `m = n b x y κ` (`n ∈ U_{R,Q}(𝔸)`, `b` in the relative positive split
component of `R ∩ M_Q` with coroot coordinates `y_α(b)`, `x` in the chamber of the Siegel torus of
`M_R`, `y ∈ Ω_M`, `κ ∈ K'`) and for `g ∈ Ω_g`. Here `s_α = Re ⟨ω, α̌_R − (α̌_R)_Q⟩` for the projected
coroot `α̌_R`, `δ` is the modulus of the Siegel torus of `M_R` and `σ(x) = 1 + ∑_β |log |β(x)||`. -/
theorem exists_leviPairing_chart_bound [IsAffine G.X.left] {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (hle : Q[SR] ≤ Q[SQ])
    {K' : Subgroup (AdelicGroupPoints F M[SQ])}
    (hK' : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K')
    {Tm : CommGroupScheme (Spec (CommRingCat.of F))} (k : Tm ⟶ (low[SQ]).T)
    (hsetupM : IsSiegelAlgebraicSetup F (ML[SQ, SR, hle]) (low[SQ]).T
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν Tm k)
    (Tp : V T) {f₁ f₂ : Points → ℂ}
    (hfu₁ : ∀ (u : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR]))) (z : Points),
      f₁ ((u : Points) * z) = f₁ z)
    (hdec₁ : ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
      ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖f₁ (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    (hfu₂ : ∀ (u : AdelicSubgroupPoints.adelicPoints F G
        (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR]))) (z : Points),
      f₂ ((u : Points) * z) = f₂ z)
    (hdec₂ : ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
      ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖f₂ (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    (Ωg : Set Points) (hΩg : IsCompact Ωg) (t : ℝ≥0ˣ)
    (ΩM : Set (AdelicGroupPoints F (ML[SQ, SR, hle]))) (hΩM : IsCompact ΩM) (dM : ℕ) :
    ∃ (c : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ) (r B : ℝ), 0 ≤ r ∧ 0 ≤ B ∧
      ∀ ω : V T →ₗ[ℝ] ℂ, ∃ E : ℝ, ∀ g ∈ Ωg, ∀ (n : N[SQ, SR, hle]) (b : B[SQ, SR, hle]),
      ∀ x ∈ weakSimpleRootChamber F Tm (low[SQ]).T k (ML[SQ, SR, hle])
        ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t,
      ∀ y ∈ ΩM, ∀ κ ∈ K', ∀ zM : Points,
        zM = map F M[SQ] G ι[SQ] ((n : AdelicGroupPoints F M[SQ]) *
          (mL[SQ, SR, hle] (pp[SQ, SR, hle] b.val) *
            mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x * y)) * κ) →
        ‖f₁ (zM * g)‖ * ‖f₂ (zM * g)‖ *
          Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
              (height hi hK hρ zM) -
            ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
              (height hi hK hρ zM))).re *
          ‖((ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
            (height hi hK hρ zM - Tp) : ℤ) : ℂ)‖ ≤
        (if ∀ α, c α < (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α then
            B * Real.exp E * Real.exp (∑ α,
              (sQ[ω, SQ, SR, hle, α] *
                (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α +
              r * |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|))
          else 0) *
          ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν) (j := k) x :
            ℝ≥0) : ℝ) *
          (siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x)⁻¹ ^ dM := by
  classical
  have hKs : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr fun β hβ => hKs (hRQ hβ)
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  -- a finite set of characters spanning `X(T) ⊗ ℚ`
  obtain ⟨Zχ, hZ, -, hspan⟩ := exists_finite_ambient_characters_span F i ν hG hi hν
  let SΔ : Finset Roots := simpleFinset ν hG hi
  let S : Finset Roots := SΔ ∪ hZ.toFinset
  have hS : ratSpan (S : Set Roots) = ⊤ := by
    have hSe : (S : Set Roots) = Δ ∪ Zχ := by
      ext χ
      simp only [S, SΔ, Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union, Finset.mem_coe,
        mem_simpleFinset hG hi]
    rw [hSe]
    exact hspan
  -- the compact sets
  let cMap : AdelicGroupPoints F (ML[SQ, SR, hle]) × AdelicGroupPoints F M[SQ] → Points :=
    fun q => map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] q.1 * q.2)
  have hcMap : Continuous cMap :=
    (map F M[SQ] G ι[SQ]).continuous.comp
      (((mL[SQ, SR, hle]).continuous.comp continuous_fst).mul continuous_snd)
  let Ω₀ : Set Points := cMap '' (ΩM ×ˢ (K' : Set (AdelicGroupPoints F M[SQ])))
  have hΩ₀ : IsCompact Ω₀ := (hΩM.prod hK'.isCompact).image hcMap
  have hΩ : IsCompact (Ω₀ * Ωg) := hΩ₀.mul hΩg
  -- the decay of `f₁`, `f₂`
  obtain ⟨r₁, hr₁, hdecr₁⟩ := hdec₁ (Ω₀ * Ωg) hΩ (Real.log ((t : ℝ≥0) : ℝ)) S hS
  obtain ⟨r₂, hr₂, hdecr₂⟩ := hdec₂ (Ω₀ * Ωg) hΩ (Real.log ((t : ℝ≥0) : ℝ)) S hS
  -- the cutoff
  have hcont : Continuous fun c : Points => ∑ α ∈ SQ \ SR,
      |eval T α (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c - Tp))| := by
    refine continuous_finsetSum _ fun α _ => ?_
    have h := continuous_linear_height hi hK hρ
      ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
    have h2 : Continuous fun c : Points =>
        |((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)))
            (height hi hK hρ c) -
          ((eval T α).comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots))) Tp| :=
      (h.sub continuous_const).abs
    refine h2.congr fun c => ?_
    simp only [LinearMap.comp_apply, map_sub]
  obtain ⟨Mc, hMc⟩ := hΩ₀.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨Cy, hCy, hCyb⟩ :=
    (low[SQ]).exists_lower_bound_of_relativeSplitVector (L[SQ, SR, hle])
  set M₀ := max Mc 0 with hM₀
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  -- the characters of `S` on the two components of the height
  have hχ : ∀ χ : Roots, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ y, |eval T χ ((low[SQ]).relativeSplitVector (L[SQ, SR, hle]) y)| ≤ C₁ * ∑ α, |y α|) ∧
      (∀ v ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val, ∀ R : ℝ, 0 ≤ R →
        (∀ β ∈ (L[SQ, SR, hle]).val, |eval T β v| ≤ R) → |eval T χ v| ≤ C₂ * R) := fun χ => by
    obtain ⟨C₁, h1, h1'⟩ := (low[SQ]).exists_abs_relativeSplitVector_le (L[SQ, SR, hle]) (eval T χ)
    obtain ⟨C₂, h2, h2'⟩ :=
      (low[SQ]).exists_abs_le_of_mem_corootSubspace (L[SQ, SR, hle]) (eval T χ)
    exact ⟨C₁, C₂, h1, h2, h1', h2'⟩
  choose C₁ C₂ hC₁ hC₂ hC₁b hC₂b using hχ
  set D₁ := ∑ χ ∈ S, C₁ χ with hD₁
  set D₂ := ∑ χ ∈ S, C₂ χ with hD₂
  have hD₁0 : 0 ≤ D₁ := Finset.sum_nonneg fun χ _ => hC₁ χ
  have hD₂0 : 0 ≤ D₂ := Finset.sum_nonneg fun χ _ => hC₂ χ
  set Dm := D₁ + D₂ with hDm
  have hDm0 : 0 ≤ Dm := add_nonneg hD₁0 hD₂0
  -- the decay on the chamber of the Levi
  obtain ⟨nn, Cn, hCn, hchamber⟩ :=
    (low[SQ]).exists_leviChamber_exp_le (L[SQ, SR, hle]) k hSRL t (r₁ * Dm + r₂ * Dm) dM
  obtain ⟨B₁, hB₁⟩ := hdecr₁ nn
  obtain ⟨B₂, hB₂⟩ := hdecr₂ 0
  have hBB : 0 ≤ |B₁| * |B₂| * Cn := mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCn
  refine ⟨fun _ => -(Cy * M₀) - 1, r₁ * Dm + r₂ * Dm, |B₁| * |B₂| * Cn,
    add_nonneg (mul_nonneg hr₁ hDm0) (mul_nonneg hr₂ hDm0), hBB, fun ω => ?_⟩
  -- the exponent
  let ω' : V T →ₗ[ℝ] ℂ :=
    ω.comp (LinearMap.id - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots))
  have hω' : ∀ v : V T, ω' v =
      ω (v - ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) v) := fun v => rfl
  have hcontE : Continuous fun c : Points =>
      (ω' (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ c))).re :=
    Complex.continuous_re.comp (continuous_complexLinear_height hi hK hρ
      (ω'.comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots))))
  obtain ⟨E, hE⟩ := hΩ₀.exists_bound_of_continuousOn hcontE.continuousOn
  refine ⟨E, ?_⟩
  intro g hg n b x hx y hy κ hκ zM hzM
  have hσ := one_le_siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x
  set σx := siegelRootLogSize ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν k x with hσx
  have hRHS : 0 ≤ ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν)
      (j := k) x : ℝ≥0) : ℝ) * σx⁻¹ ^ dM :=
    mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
  -- the chart point
  obtain ⟨a, hz, hH⟩ := (𝓕).exists_chart_eq_torus Q[SQ] Q[SR] hle hK' k n b x y κ 1
  set c₀ := map F M[SQ] G ι[SQ] (mL[SQ, SR, hle] y * κ) with hc₀
  have hc₀Ω : c₀ ∈ Ω₀ := ⟨(y, κ), ⟨hy, hκ⟩, rfl⟩
  have hcΩ : c₀ * g ∈ Ω₀ * Ωg := Set.mul_mem_mul hc₀Ω hg
  let u : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range ((𝓕).iU Q[SR] ≫ (𝓕).p Q[SR])) :=
    ⟨_, (𝓕).map_intrinsicRadical_mem hle n⟩
  have hzA : zM = (u : Points) * (positiveTorusMap F i a * c₀) := by
    rw [mul_one, mul_one] at hz
    exact hzM.trans (hz.trans (congrArg (fun w => (u : Points) * (w * c₀))
      (positiveTorusMap_apply (F := F) (i := i) a).symm))
  have hzg : zM * g = (u : Points) * (positiveTorusMap F i a * (c₀ * g)) := by
    rw [hzA, mul_assoc, mul_assoc]
  -- heights
  set vb : V T := (low[SQ]).relativeSplitVector (L[SQ, SR, hle])
    ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b) with hvb
  set vx : V T := (low[SQ]).minimalHeight hK' (mL[SQ, SR, hle] (bM[SQ, SR, hle, k] x)) with hvx
  have hHA : height hi hK hρ (positiveTorusMap F i a) = vb + vx :=
    (height_positiveTorusMap_eq_intrinsic hG hi hν hK hρ SQ hK' a).trans hH
  have hHz : height hi hK hρ zM = vb + vx + height hi hK hρ c₀ := by
    rw [hzA, height_familyRadical_mul hG hi hν hK hρ u, height_positiveTorusMap_mul hi hK hρ a c₀,
      hHA]
  have hvxmem : vx ∈ ArthurRelative.corootSubspace (low[SQ]).coroots (L[SQ, SR, hle]).val :=
    (low[SQ]).minimalHeight_positiveMap_mem (L[SQ, SR, hle]) hK' k hsetupM x
  have hvxβ : ∀ β, eval T β vx = characterLog F Tm.toGrp x.val (k ≫ β) := fun β =>
    (low[SQ]).eval_minimalHeight_positiveMap (L[SQ, SR, hle]) hK' k x β
  have hvbβ : ∀ β ∈ (L[SQ, SR, hle]).val, eval T β vb = 0 := fun β hβ =>
    (low[SQ]).eval_relativeSplitVector (L[SQ, SR, hle]) hβ _
  have hβtorus : ∀ β ∈ (L[SQ, SR, hle]).val,
      β ∈ simpleRelativeRoots ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν := fun β hβ => by
    rw [(low[SQ]).simpleRelativeRoots_torus_eq (L[SQ, SR, hle])]
    exact hβ
  have hvxσ : ∀ β ∈ (L[SQ, SR, hle]).val, |eval T β vx| ≤ σx := fun β hβ => by
    rw [hvxβ β]
    exact (low[SQ]).abs_characterLog_le_siegelRootLogSize (L[SQ, SR, hle]) k x hβ
  -- the level projections of the height
  have hc' : (low[SQ]).i ≫ ι[SQ] = i := (𝓕).torus_comp Q[SQ]
  have hnest := @nestedProjectedCoroots F _ G M[SQ] _ _ T i
    (low[SQ]).i _ (low[SQ]).maximalSplit.isSplitSubtorus.mono hG hi (low[SQ]).connectedReductive
    (low[SQ]).maximalSplit ι[SQ] ν D (low[SQ]).coroots hc' hν
    (low[SQ]).generic (L[SQ, SR, hle]).val (Q[SR]).property (L[SQ, SR, hle]).property
  have hπb : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) vb = vb := by
    rw [← hI, ← hnest.1]
    exact (low[SQ]).levelProjection_relativeSplitVector (L[SQ, SR, hle]) _
  have hπx : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) vx = 0 := by
    rw [← hI, ← hnest.1]
    exact (low[SQ]).levelProjection_eq_zero_of_mem_corootSubspace (L[SQ, SR, hle]) hvxmem
  have hπz : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ zM - Tp) = vb + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c₀ - Tp) := by
    rw [hHz, show vb + vx + height hi hK hρ c₀ - Tp = vb + vx + (height hi hK hρ c₀ - Tp) by abel,
      map_add, map_add, hπb, hπx, add_zero]
  have hπz' : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM) =
      vb + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ c₀) := by
    rw [hHz, map_add, map_add, hπb, hπx, add_zero]
  -- the right side is nonnegative
  have hRHS' : 0 ≤ (if ∀ α, -(Cy * M₀) - 1 <
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α then
      |B₁| * |B₂| * Cn * Real.exp E * Real.exp (∑ α,
        (sQ[ω, SQ, SR, hle, α] *
          (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α +
        (r₁ * Dm + r₂ * Dm) * |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|))
      else 0) *
      ((siegelModulusNN (i := (low[SQ]).torus (L[SQ, SR, hle])) (ν := (low[SQ]).ν) (j := k) x :
        ℝ≥0) : ℝ) * σx⁻¹ ^ dM := by
    rw [mul_assoc]
    refine mul_nonneg ?_ hRHS
    split_ifs
    · exact mul_nonneg (mul_nonneg hBB (Real.exp_pos _).le) (Real.exp_pos _).le
    · exact le_rfl
  -- the case `τ = 0`
  by_cases hτ0 : ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
      (height hi hK hρ zM - Tp) = 0
  · rw [hτ0, Int.cast_zero, norm_zero, mul_zero]
    exact hRHS'
  -- the support of `τ` bounds the relative split coordinates from below
  have hpos : ∀ β ∈ (SQ : Set Roots) \ (SR : Set Roots), 0 < eval T β
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM - Tp)) := by
    by_contra hcon
    apply hτ0
    rw [ArthurRelative.tau_eq hG hi D _ hKs, ite_eq_right hcon]
  have hroots := ((𝓕).intrinsicStandardRootData Q[SQ]).2.2.1
  have hyb : ∀ β ∈ simpleRelativeRoots (low[SQ]).i (low[SQ]).ν, β ∉ (L[SQ, SR, hle]).val →
      -M₀ ≤ eval T β vb := by
    intro β hβ hβL
    have h1 : β ∈ ((Q[SQ]).val : Set Roots) := (Set.ext_iff.mp hroots β).mp hβ
    have hβSQ : β ∈ SQ := h1.1
    have hβSR : β ∉ SR := fun h => hβL ((hSRL β).mp h)
    have hmem : β ∈ SQ \ SR := Finset.mem_sdiff.mpr ⟨hβSQ, hβSR⟩
    have h2 := hpos β ⟨hβSQ, hβSR⟩
    rw [hπz, map_add] at h2
    have h3 : |eval T β (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (height hi hK hρ c₀ - Tp))| ≤ M₀ := by
      have h4 := hMc c₀ hc₀Ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h4
      exact (Finset.single_le_sum (f := fun α => |eval T α (ArthurRelative.levelProjection hG hi
        ν D (SR : Set Roots) (height hi hK hρ c₀ - Tp))|) (fun _ _ => abs_nonneg _) hmem).trans
        (h4.trans (le_max_left _ _))
    obtain ⟨h3a, h3b⟩ := abs_le.mp h3
    linarith
  have hcut : ∀ α, -(Cy * M₀) - 1 <
      (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α := fun α => by
    have := hCyb _ M₀ hM₀0 hyb α
    linarith
  rw [ite_eq_left hcut]
  -- the bounds of the characters of `S`
  set Y := ∑ α, |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α| with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Rx := Dm * (Y + σx) with hRx
  have hRx0 : 0 ≤ Rx := mul_nonneg hDm0 (by linarith)
  have hSbound : ∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ Rx := by
    intro χ hχS
    rw [hHA, map_add]
    have h1 := hC₁b χ ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b)
    have h2 := hC₂b χ vx hvxmem σx (by linarith) hvxσ
    have h1' : C₁ χ ≤ D₁ := Finset.single_le_sum (fun χ _ => hC₁ χ) hχS
    have h2' : C₂ χ ≤ D₂ := Finset.single_le_sum (fun χ _ => hC₂ χ) hχS
    calc |eval T χ vb + eval T χ vx| ≤ |eval T χ vb| + |eval T χ vx| := abs_add_le _ _
      _ ≤ C₁ χ * Y + C₂ χ * σx := add_le_add h1 h2
      _ ≤ D₁ * Y + D₂ * σx := add_le_add (mul_le_mul_of_nonneg_right h1' hY0)
          (mul_le_mul_of_nonneg_right h2' (by linarith))
      _ ≤ Dm * (Y + σx) := by
          rw [hDm]
          nlinarith [mul_nonneg hD₁0 (show (0 : ℝ) ≤ σx by linarith), mul_nonneg hD₂0 hY0]
  have hlogβ : ∀ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a)) =
      characterLog F Tm.toGrp x.val (k ≫ β) := by
    intro β hβ
    rw [hHA, map_add, hvbβ β ((hSRL β).mp hβ), zero_add, hvxβ β]
  have hτ : ∀ β ∈ SR, Real.log ((t : ℝ≥0) : ℝ) ≤
      eval T β (height hi hK hρ (positiveTorusMap F i a)) := by
    intro β hβ
    rw [hlogβ β hβ]
    exact (mem_weakSimpleRootChamber_iff_log F Tm (low[SQ]).T k (ML[SQ, SR, hle])
      ((low[SQ]).torus (L[SQ, SR, hle])) (low[SQ]).ν t x).mp hx β (hβtorus β ((hSRL β).mp hβ))
  have hsumβ : ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a)) =
      ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β) :=
    Finset.sum_congr rfl hlogβ
  -- the factors
  have hA : ‖f₁ (zM * g)‖ ≤ |B₁| * Real.exp (r₁ * Dm * (Y + σx)) *
      Real.exp (-(nn : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
    rw [hzg, hfu₁ u, ← hsumβ, mul_assoc r₁]
    exact (hB₁ a Rx hRx0 hSbound hτ _ hcΩ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self B₁) (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hB : ‖f₂ (zM * g)‖ ≤ |B₂| * Real.exp (r₂ * Dm * (Y + σx)) *
      Real.exp (-((0 : ℕ) : ℝ) * ∑ β ∈ SR, characterLog F Tm.toGrp x.val (k ≫ β)) := by
    rw [hzg, hfu₂ u, ← hsumβ, mul_assoc r₂]
    exact (hB₂ a Rx hRx0 hSbound hτ _ hcΩ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self B₂) (Real.exp_pos _).le) (Real.exp_pos _).le)
  -- the exponent
  have hnestQ : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM)) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ zM) :=
    levelProjection_nested hG hi D hν (Finset.coe_subset.mpr hRQ) hKs _
  have hsplit : ω' vb = ∑ α, ω' ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
      pc[SQ, SR, hle, α]) :=
    (congrArg ω' ((low[SQ]).relativeSplitVector_apply (L[SQ, SR, hle]) _)).trans (map_sum ω' _ _)
  have hsm : ∀ α, (ω' ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
      pc[SQ, SR, hle, α])).re =
      (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α *
        sQ[ω, SQ, SR, hle, α] := by
    intro α
    have h : ω' ((low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
        pc[SQ, SR, hle, α]) =
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α •
          ω' pc[SQ, SR, hle, α] := map_smul ω' _ _
    rw [h, Complex.real_smul, Complex.re_ofReal_mul]
    rfl
  have hX : (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ zM) -
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ zM))).re ≤
      ∑ α, (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α *
        sQ[ω, SQ, SR, hle, α] + E := by
    rw [← hnestQ, ← hω', hπz', map_add, Complex.add_re, hsplit, Complex.re_sum]
    simp only [hsm]
    have h := hE c₀ hc₀Ω
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self (ω' (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ c₀))).re]
  have hreal := chart_product_le hA hB hX (hchamber x hx) (norm_nonneg _) (abs_nonneg B₁)
    (abs_nonneg B₂)
  have hS2 : ∑ α, (sQ[ω, SQ, SR, hle, α] *
        (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α +
      (r₁ * Dm + r₂ * Dm) * |(low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α|) =
      ∑ α, (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, hle]) b α *
        sQ[ω, SQ, SR, hle, α] +
        (r₁ * Dm + r₂ * Dm) * Y := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun α _ => mul_comm _ _
  rw [hS2]
  have hτ1 := ArthurRelative.norm_tau_le hG hi ν D (SR : Set Roots) (SQ : Set Roots)
    (height hi hK hρ zM - Tp)
  have hL0 : 0 ≤ ‖f₁ (zM * g)‖ * ‖f₂ (zM * g)‖ *
      Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (height hi hK hρ zM) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (height hi hK hρ zM))).re :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  exact (mul_le_of_le_one_right hL0 hτ1).trans hreal

/-! ### The kernel of the Levi pairing -/

section Kernel

local notation "Pᵣ[" J "]" => parabolicRationalSubgroup F (Standard.parabolicHom i ν J)

/-- The `R`-term kernel of the weighted adelic integral `leviTwistedTruncatedInnerProduct`
with the split-direction factor `β(y(m)) m^{-(x + x̄')}` removed. Its value at `z`, `g` in
`G(𝔸)` is the product of `Λ^{T,R}φ(z g)`, `conj(Λ^{T,R}ψ(z g))`,
`e^{ω(H_R(z) − H_Q(z))}` and `τ_R^Q(H_0(z) − T)`, with `Δ_0^R = SR` and `Δ_0^Q = SQ`.
At `z = m ∈ M_Q(𝔸)` and `g = k ∈ K`, restoring the factor gives
`leviTwistedPairingIntegrand`. -/
def leviPairingKernel (SR SQ : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ)
    (z g : Points) : ℂ :=
  relativeTruncation hG hi D hK hρ SR Tp φ (z * g) *
    (starRingEnd ℂ) (relativeTruncation hG hi D hK hρ SR Tp ψ (z * g)) *
    Complex.exp (ω
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z))) *
    (ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ z - Tp) : ℂ)

/-- `|Λ^{T,R}φ(z g) conj(Λ^{T,R}ψ(z g)) e^{ω(H_R(z) − H_Q(z))} τ_R^Q(H_0(z) − T)| =
|Λ^{T,R}φ(z g)| |Λ^{T,R}ψ(z g)| e^{Re ω(H_R(z) − H_Q(z))} |τ_R^Q(H_0(z) − T)|`. -/
theorem norm_leviPairingKernel (SR SQ : Finset Roots) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (φ ψ : Points → ℂ) (z g : Points) :
    ‖leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ z g‖ =
      ‖relativeTruncation hG hi D hK hρ SR Tp φ (z * g)‖ *
        ‖relativeTruncation hG hi D hK hρ SR Tp ψ (z * g)‖ *
        Real.exp (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
            (height hi hK hρ z) -
          ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
            (height hi hK hρ z))).re *
        ‖((ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
          (height hi hK hρ z - Tp) : ℤ) : ℂ)‖ := by
  unfold leviPairingKernel
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp]

include hν in
/-- **The kernel of the Levi pairing is jointly measurable**, for measurable `φ`, `ψ` left
invariant under the rational points of the unipotent radicals of the standard parabolic subgroups
contained in `R`. -/
theorem measurable_leviPairingKernel {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφm : Measurable φ) (hψm : Measurable ψ)
    (hφ : ∀ S ⊆ SR, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      φ (r * g) = φ g)
    (hψ : ∀ S ⊆ SR, ∀ r ∈ rationalImage F (Standard.unipotentHom i ν (S : Set Roots)), ∀ g,
      ψ (r * g) = ψ g) :
    Measurable fun q : Points × Points =>
      leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ q.1 q.2 := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hmul : Measurable fun q : Points × Points => q.1 * q.2 := measurable_fst.mul measurable_snd
  have hc : Continuous fun z : Points => ω
      (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z)) :=
    continuous_complexLinear_height hi hK hρ
      (ω.comp (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)))
  unfold leviPairingKernel
  exact ((((measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hφm hφ).comp hmul).mul
    (Complex.continuous_conj.measurable.comp
      ((measurable_relativeTruncation hG hi hν D hK hρ hSR Tp hψm hψ).comp hmul))).mul
    ((Complex.measurable_exp.comp hc.measurable).comp measurable_fst)).mul
    ((measurable_tau_relative hG hi D hK hρ _ hSQΔ Tp).comp measurable_fst)

include hν in
/-- **The kernel of the Levi pairing is left invariant under `R(F)` in its first variable**, for
`φ`, `ψ` left invariant under `R(F)`: the relative truncations `Λ^{T,R}` preserve this invariance,
`H_R` and `H_Q` are invariant under `R(F) ⊆ Q(F)`, and `τ_R^Q` only depends on `H_R`. -/
theorem leviPairingKernel_rational_mul {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      φ (r * x) = φ x)
    (hψ : ∀ r ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)), ∀ x,
      ψ (r * x) = ψ x)
    {z₀ : Points} (hz₀ : z₀ ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (z g : Points) :
    leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (z₀ * z) g =
      leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ z g := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  let a : rationalSubgroup F G := ⟨z₀, rationalImage_le_rationalSubgroup _ hz₀⟩
  have ha : a ∈ Pᵣ[(SR : Set Roots)] := (mem_parabolicRationalSubgroup_iff a).mpr hz₀
  have haQ : a ∈ Pᵣ[(SQ : Set Roots)] :=
    parabolicRationalSubgroup_mono hG hi hν (Finset.coe_subset.mpr hRQ) hSQΔ ha
  have hφP : ∀ b ∈ Pᵣ[(SR : Set Roots)], ∀ x, φ ((b : Points) * x) = φ x :=
    fun b hb x => hφ b ((mem_parabolicRationalSubgroup_iff b).mp hb) x
  have hψP : ∀ b ∈ Pᵣ[(SR : Set Roots)], ∀ x, ψ ((b : Points) * x) = ψ x :=
    fun b hb x => hψ b ((mem_parabolicRationalSubgroup_iff b).mp hb) x
  have h1 : relativeTruncation hG hi D hK hρ SR Tp φ (z₀ * (z * g)) =
      relativeTruncation hG hi D hK hρ SR Tp φ (z * g) :=
    relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSRΔ hφP ⟨a, ha⟩ (z * g)
  have h2 : relativeTruncation hG hi D hK hρ SR Tp ψ (z₀ * (z * g)) =
      relativeTruncation hG hi D hK hρ SR Tp ψ (z * g) :=
    relativeTruncation_rationalParabolic_mul hG hi hν D hK hρ Tp hSRΔ hψP ⟨a, ha⟩ (z * g)
  have h3 : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
      (height hi hK hρ (z₀ * z)) =
      ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) :=
    levelProjection_height_rationalParabolic_mul hG hi hν D hK hρ hSRΔ a ha z
  have h4 : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
      (height hi hK hρ (z₀ * z)) =
      ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z) :=
    levelProjection_height_rationalParabolic_mul hG hi hν D hK hρ hSQΔ a haQ z
  have h5 : ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
      (height hi hK hρ (z₀ * z) - Tp) =
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ z - Tp) :=
    tau_rationalParabolic_mul hG hi hν D hK hρ hSRΔ hSQΔ Tp a ha z
  unfold leviPairingKernel
  rw [mul_assoc z₀ z g, h1, h2, h3, h4, h5]

include hν in
/-- **Central torus points pass from the first to the second variable of the kernel.** Let `t` be
a point of the maximal split torus whose logarithm is the functional of a real cocharacter
`v ∈ 𝔞_Q`, and `z ∈ G(𝔸)` a point commuting with the image of `t`. Then the kernel at `(t z, g)`
is the kernel at `(z, t g)`: `H_0(t z) = H_0(t) + H_0(z)` with `H_0(t) ∈ 𝔞_Q ⊆ 𝔞_R`, so that
`H_R − H_Q` and `τ_R^Q` do not see `t`. -/
theorem leviPairingKernel_torus_mul {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) (φ ψ : Points → ℂ)
    (t : AdelicGroupPoints F T.toGrp) {v : V T} (hv : v ∈ rootAnnihilator T (SQ : Set Roots))
    (ht : characterLog F T.toGrp t = cocharacterFunctional v) {z : Points}
    (hcomm : Commute (map F T.toGrp G i t) z) (g : Points) :
    leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F T.toGrp G i t * z) g =
      leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ z (map F T.toGrp G i t * g) := by
  classical
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have hH := height_torus_mul hi hK hρ t z
  have hmem := height_torus_mem_rootAnnihilator hi hK hρ t hv ht
  generalize height hi hK hρ (map F T.toGrp G i t) = w at hH hmem
  have hmemR : w ∈ rootAnnihilator T (SR : Set Roots) :=
    (mem_rootAnnihilator _ _).mpr fun α hα => (mem_rootAnnihilator _ _).mp hmem α (hRQ hα)
  have hπR : ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (w + height hi hK hρ z) =
      w + ArthurRelative.levelProjection hG hi ν D (SR : Set Roots) (height hi hK hρ z) := by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hmemR]
  have hπQ : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (w + height hi hK hρ z) =
      w + ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots) (height hi hK hρ z) := by
    rw [map_add, ArthurRelative.levelProjection_eq_self hG hi D hν hSQΔ hmem]
  have hτ : ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots)
      (w + height hi hK hρ z - Tp) =
      ArthurRelative.tau hG hi ν D (SR : Set Roots) (SQ : Set Roots) (height hi hK hρ z - Tp) := by
    rw [ArthurRelative.tau_eq hG hi D _ hSQΔ, ArthurRelative.tau_eq hG hi D _ hSQΔ]
    refine if_congr (forall₂_congr fun β hβ => ?_) rfl rfl
    rw [show w + height hi hK hρ z - Tp = w + (height hi hK hρ z - Tp) by abel, map_add,
      ArthurRelative.levelProjection_eq_self hG hi D hν hSRΔ hmemR, map_add,
      (mem_rootAnnihilator _ _).mp hmem β hβ.1, zero_add]
  unfold leviPairingKernel
  rw [hH, hπR, hπQ, hτ, add_sub_add_left_eq_sub, hcomm.eq, mul_assoc z (map F T.toGrp G i t) g]

end Kernel

/-! ### The Levi pairing in the coordinates `M_Q(𝔸) = A_Q × M_Q(𝔸)¹` -/

set_option quotPrecheck false in
local notation "eB[" SQ "," SR "," h "]" =>
  (low[SQ]).relativeSplitCoordinatesEquiv (L[SQ, SR, h])
set_option quotPrecheck false in
local notation "dens[" SQ "," SR "," h "]" =>
  (low[SQ]).relativeSplitDensityCoefficient (L[SQ, SR, h])

/-- `(R ∩ M_Q)(F) ⊆ R(F)`: the image in `G(𝔸)` of a rational point of the parabolic subgroup
`R ∩ M_Q` of `M_Q` is a rational point of the standard parabolic subgroup `R` of `G`. -/
theorem map_intrinsicParabolic_mem_rationalImage_standard [IsAffine G.X.left]
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) {g₀ : AdelicGroupPoints F M[SQ]}
    (hg₀ : g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle]))) :
    map F M[SQ] G ι[SQ] g₀ ∈ rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
  obtain ⟨z, rfl⟩ := hg₀
  rw [← rationalImage_familyParabolic hG hi hν (hRQ.trans hSQ)]
  change map F M[SQ] G ι[SQ] (map F ((low[SQ]).P (L[SQ, SR, hle])) M[SQ]
    ((low[SQ]).p (L[SQ, SR, hle])) (rational F ((low[SQ]).P (L[SQ, SR, hle])) z)) ∈ _
  rw [← map_comp_apply_of_hom]
  exact (𝓕).map_intrinsicParabolic_mem_rationalImage hle z

/-- **The central split component passes from the first to the second variable of the kernel.**
For a positive point `b` of the split component `A_Q` of `M_Q`, `m ∈ M_Q(𝔸)` and `g ∈ G(𝔸)`, the
kernel of the Levi pairing at `(b m, g)` is its value at `(m, b g)`. -/
theorem leviPairingKernel_positivePointMap_mul [IsAffine G.X.left] {SQ SR : Finset Roots}
    (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ)
    (φ ψ : Points → ℂ) (b : intrinsicSubgroup F ((𝓕).A Q[SQ])) (m : AdelicGroupPoints F M[SQ])
    (g : Points) :
    leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
        (map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b * m)) g =
      leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] m)
        (map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) * g) := by
  obtain ⟨t, v, hv, hat, htv⟩ := (𝓕).exists_torus_of_positivePointMap Q[SQ] b
  have hv' : v ∈ rootAnnihilator T (SQ : Set Roots) := by
    have h : v ∈ rootAnnihilator T ((SQ : Set Roots) ∩ Δ) := hv
    rwa [Set.inter_eq_left.mpr fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)] at h
  have hc : IsCentral ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent.1.2
  have hat' : map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b) =
      map F T.toGrp G i t := hat
  have hcomm : Commute (map F T.toGrp G i t) (map F M[SQ] G ι[SQ] m) := by
    have h := (positivePointMap_commute F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) hc b m).map
      (map F M[SQ] G ι[SQ])
    rw [hat'] at h
    exact h
  rw [map_mul, hat']
  exact leviPairingKernel_torus_mul hG hi hν D hK hρ hRQ hSQ Tp ω φ ψ t hv' htv hcomm g

set_option maxHeartbeats 1600000 in
/-- **The kernel of the Levi pairing on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`.** Let `R ⊆ Q` be standard
parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ`, `ψ ∈ 𝒜_Q`, `T` a truncation parameter for
which every `φ' ∈ 𝒜_R` has the decay of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`), and `Ω_g` a
compact subset of `G(𝔸)`. Then there is `C ≥ 0` such that for every `ω` with
`Re ⟨ω, α^∨⟩ < −C` for all simple roots `α`, the integrals over the chosen fundamental domain of
`(R ∩ M_Q)(F)` in `M_Q(𝔸)¹` of
`|Λ^{T,R}φ(m g)| |Λ^{T,R}ψ(m g)| e^{Re ω(H_R(m) − H_Q(m))} |τ_R^Q(H_0(m) − T)|`
are bounded uniformly for `g ∈ Ω_g`.

Proof: `Λ^{T,R}φ = Λ^{T,R}φ_R` with `φ_R ∈ 𝒜_R`; the integral is bounded by an integral over the
coordinates of a Siegel set of `M_Q` adapted to `R ∩ M_Q`
(`StandardParabolicFamily.exists_parabolicQuotient_lintegral_le`), on which the integrand is
bounded by `exists_leviPairing_chart_bound`; the remaining integral over `A_R^Q` is finite since
`Re ω(α̌_R − (α̌_R)_Q) = Re ω(α̌_R) ≤ Re ω(α̌) < −C` for the simple roots `α` of `M_Q` outside
`M_R` (`StandardParabolicFamily.lintegral_relativePositive_lt_top`). -/
theorem exists_lintegral_leviPairingKernel_le [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ) (Ωg : Set Points)
    (hΩg : IsCompact Ωg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C, ∃ Cfin : ℝ≥0∞, Cfin < ∞ ∧
      ∀ g ∈ Ωg, ∫⁻ n in LeftCosetSpace.fundamentalDomain
          (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
          (isDiscrete_parabolicRationalNormOneSubgroup _),
        ‖leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
          (map F M[SQ] G ι[SQ] (n : AdelicGroupPoints F M[SQ])) g‖ₑ ∂Measure.haar ≤ Cfin := by
  classical
  have hSR : SR ⊆ simpleFinset ν hG hi := hRQ.trans hSQ
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have hSRΔ : (SR : Set Roots) ⊆ Δ := fun β hβ => hSQΔ (hRQ hβ)
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have : IsAffineHom (ML[SQ, SR, hle]).X.hom :=
    ((low[SQ]).isCompatible (L[SQ, SR, hle])).levi.isConnectedReductive.isAffineHom
  have : Mono (low[SQ]).i.hom.hom.left := (low[SQ]).maximalSplit.isSplitSubtorus.mono
  obtain ⟨K', hK'⟩ := AdelicGroupPoints.parabolicIwasawaStatement F M[SQ]
    (low[SQ]).connectedReductive _ ((low[SQ]).p (low[SQ]).bot)
    ((low[SQ]).isCompatible (low[SQ]).bot).parabolic
  have hK'I : IsIwasawaCompact ((low[SQ]).p (low[SQ]).bot) K' := hK'.isIwasawaCompact
  -- Siegel coordinates of `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`
  obtain ⟨Tm, k, hsetupM⟩ := (low[SQ]).exists_leviSiegelAlgebraicSetup (L[SQ, SR, hle])
  obtain ⟨ΩN, t, ΩM, dM, Lc, da, -, hΩM, hLc, hda, -, hGEN⟩ :=
    (low[SQ]).exists_parabolicQuotient_lintegral_le (L[SQ, SR, hle]) hK'I k hsetupM
  -- the constant terms along `R` and the bound on the chart
  have hφR := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle φ hφ
  have hψR := constantTermAutomorphy F G (𝓕) Kinf rho hsmooth hrho _ _ hle ψ hψ
  have hΛφ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hφc hφ.1
  have hΛψ := relativeTruncation_familyConstantTerm hG hi hν D hK hρ hRQ hSQ Tp hψc hψ.1
  have hdecφ := hLG _ hφR
  have hdecψ := hLG _ hψR
  rw [hΛφ] at hdecφ
  rw [hΛψ] at hdecψ
  have hfuφ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hφc hφ.1
  have hfuψ := relativeTruncation_familyRadical_mul hG hi hν D hK hρ hRQ hSQ Tp hψc hψ.1
  obtain ⟨c, r, B, hr, hB, hbound⟩ := exists_leviPairing_chart_bound hG hi hν D hK hρ hSQ hRQ hle
    hK'I k hsetupM Tp hfuφ hdecφ hfuψ hdecψ Ωg hΩg t ΩM hΩM dM
  have hdsum : 0 ≤ ∑ α, |dens[SQ, SR, hle] α| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨r + ∑ α, |dens[SQ, SR, hle] α|, add_nonneg hr hdsum, fun ω hω => ?_⟩
  obtain ⟨E, hE⟩ := hbound ω
  -- the exponents in the coroot coordinates
  have hω' : ∀ β : Δ, (ω (D.realCoroot
      ⟨β.1, simpleRelativeRoots_subset_relativeRoots i ν β.2⟩)).re <
      -(r + ∑ α, |dens[SQ, SR, hle] α|) := hω
  have hI : ((L[SQ, SR, hle]).val : Set Roots) = (SR : Set Roots) := by
    change (SR : Set Roots) ∩ Δ = (SR : Set Roots)
    exact Set.inter_eq_left.mpr hSRΔ
  have hSRL : ∀ β, β ∈ SR ↔ β ∈ (L[SQ, SR, hle]).val := fun β => by
    rw [← Finset.mem_coe, ← hI]
    exact Iff.rfl
  have hroots := ((𝓕).intrinsicStandardRootData Q[SQ]).2.2.1
  have hc' : (low[SQ]).i ≫ ι[SQ] = i := (𝓕).torus_comp Q[SQ]
  have hnest := @nestedProjectedCoroots F _ G M[SQ] _ _ T i
    (low[SQ]).i _ (low[SQ]).maximalSplit.isSplitSubtorus.mono hG hi (low[SQ]).connectedReductive
    (low[SQ]).maximalSplit ι[SQ] ν D (low[SQ]).coroots hc' hν
    (low[SQ]).generic (L[SQ, SR, hle]).val (Q[SR]).property (L[SQ, SR, hle]).property
  have hs : ∀ α : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]),
      sQ[ω, SQ, SR, hle, α] + r + |dens[SQ, SR, hle] α| < 0 := by
    intro α
    have hα := Finset.mem_filter.mp α.property
    have hαlow : α.val ∈ simpleRelativeRoots (low[SQ]).i (low[SQ]).ν :=
      (mem_simpleFinset _ _).mp hα.1
    have hαQ : α.val ∈ ((Q[SQ]).val : Set Roots) := (Set.ext_iff.mp hroots α.val).mp hαlow
    have hαSQ : α.val ∈ (SQ : Set Roots) := hαQ.1
    have hαΔ : α.val ∈ Δ := hαQ.2
    have hαSR : α.val ∉ (SR : Set Roots) := fun h => hα.2 ((hSRL α.val).mp h)
    have hpc : (pc[SQ, SR, hle, α] : V T) =
        ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩) := by
      have h := hnest.2 ⟨α.val, simpleRelativeRoots_subset_relativeRoots (low[SQ]).i (low[SQ]).ν
        hαlow⟩ ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩ rfl
      rw [← hI]
      exact h
    have hzero : ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
        (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩) = 0 := by
      have hv : D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩ ∈
          ArthurRelative.corootSubspace D (SQ : Set Roots) :=
        Submodule.subset_span ⟨⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩,
          hαSQ, rfl⟩
      rw [← ArthurRelative.levelProjection_eq_projectionOnto hG hi hν D hSQΔ,
        Submodule.projectionOnto_apply_of_mem_right _ hv]
      rfl
    have hgen : ∀ x : V T, x = ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩) →
        ((LinearMap.comp ω (LinearMap.id -
          ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots))) x).re =
        (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩))).re := by
      intro x hx
      subst hx
      change (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
          (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩) -
        ArthurRelative.levelProjection hG hi ν D (SQ : Set Roots)
          (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
            (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩)))).re = _
      rw [levelProjection_nested hG hi D hν (Finset.coe_subset.mpr hRQ) hSQΔ, hzero, sub_zero]
    have h1 := ArthurRelative.re_apply_levelProjection_realCoroot_le hG hi D hν hSRΔ hαΔ hαSR ω
      (fun β hβ => (hω' ⟨β, hSRΔ hβ⟩).le.trans (by linarith))
    have h2 := hω' ⟨α.val, hαΔ⟩
    have h3 : |dens[SQ, SR, hle] α| ≤ ∑ α, |dens[SQ, SR, hle] α| :=
      Finset.single_le_sum (f := fun α => |dens[SQ, SR, hle] α|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ α)
    have h4 : (ω (ArthurRelative.levelProjection hG hi ν D (SR : Set Roots)
        (D.realCoroot ⟨α.val, simpleRelativeRoots_subset_relativeRoots i ν hαΔ⟩))).re + r +
        |dens[SQ, SR, hle] α| < 0 := by
      linarith
    exact lt_of_eq_of_lt (congrArg (fun t : ℝ => t + r + |dens[SQ, SR, hle] α|)
      (hgen _ hpc)) h4
  -- the bound in the split coordinates
  let Φ : B[SQ, SR, hle] → ℝ≥0∞ := fun b =>
    {x : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ | ∀ α, c α < x α}.indicator
      (fun x => ENNReal.ofReal (B * Real.exp E *
        Real.exp (∑ α, (sQ[ω, SQ, SR, hle, α] * x α + r * |x α|)))) (eB[SQ, SR, hle] b)
  have hfin := (low[SQ]).lintegral_relativePositive_lt_top (L[SQ, SR, hle]) da hda Φ
    (fun α => sQ[ω, SQ, SR, hle, α]) c (fun _ => r) (B * Real.exp E) (fun _ => hr) hs
    (fun _ => le_rfl)
  refine ⟨Lc * ∫⁻ b, AdelicGroupPoints.ParabolicIwasawaMeasure.relativePositiveDensity
    ((low[SQ]).p (L[SQ, SR, hle]))
    ((low[SQ]).l (L[SQ, SR, hle])) ((low[SQ]).a (L[SQ, SR, hle])) b * Φ b ∂da, ?_,
    fun g hg => ?_⟩
  · refine ENNReal.mul_lt_top hLc ?_
    rw [lintegral_congr fun b => mul_comm _ _]
    exact hfin
  -- the integrand on `M_Q(𝔸)`
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφ.1).2
  have hψU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hψ.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ.1).1
  have hψP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hψ.1).1
  let fM : AdelicGroupPoints F M[SQ] → ℝ≥0∞ := fun m =>
    ‖leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] m) g‖ₑ
  have hfm : Measurable fM :=
    ((measurable_leviPairingKernel hG hi hν D hK hρ hRQ hSQ Tp ω hφc.measurable hψc.measurable
      hφU hψU).comp ((map F M[SQ] G ι[SQ]).continuous.measurable.prodMk measurable_const)).enorm
  have hfinv : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      ∀ m : AdelicGroupPoints F M[SQ], fM (g₀ * m) = fM m := by
    intro g₀ hg₀ m
    simp only [fM]
    rw [map_mul, leviPairingKernel_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφP hψP
      (map_intrinsicParabolic_mem_rationalImage_standard hG hi hν hSQ hRQ hle hg₀)]
  have h1 := hGEN fM hfm hfinv Φ (by
    intro n _ b x hx y hy κ hκ
    have hreal := hE g hg n b x hx y hy κ hκ _ rfl
    by_cases hb : ∀ α, c α < eB[SQ, SR, hle] b α
    · rw [ite_eq_left hb] at hreal
      have h0 : 0 ≤ B * Real.exp E * Real.exp (∑ α,
          (sQ[ω, SQ, SR, hle, α] * eB[SQ, SR, hle] b α + r * |eB[SQ, SR, hle] b α|)) :=
        mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (Real.exp_pos _).le
      have hΦb : Φ b = ENNReal.ofReal (B * Real.exp E * Real.exp (∑ α,
          (sQ[ω, SQ, SR, hle, α] * eB[SQ, SR, hle] b α + r * |eB[SQ, SR, hle] b α|))) :=
        Set.indicator_of_mem (show eB[SQ, SR, hle] b ∈
          {x : (low[SQ]).relativeSimpleRoots (L[SQ, SR, hle]) → ℝ | ∀ α, c α < x α} from hb) _
      rw [hΦb]
      simp only [fM]
      rw [← ofReal_norm, norm_leviPairingKernel, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 NNReal.zero_le_coe)]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [ite_eq_right hb, zero_mul, zero_mul] at hreal
      simp only [fM]
      rw [← ofReal_norm, norm_leviPairingKernel]
      exact (ENNReal.ofReal_eq_zero.mpr hreal).le.trans bot_le)
  have h2 : ∫⁻ n in LeftCosetSpace.fundamentalDomain
        (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])))
        (isDiscrete_parabolicRationalNormOneSubgroup _),
      fM (n : AdelicGroupPoints F M[SQ]) ∂Measure.haar =
      ∫⁻ q : LeftCosetSpace (parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle]))),
        fM ((q.out : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ])
        ∂LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup _) :=
    (LeftCosetSpace.lintegral_discreteQuotientMeasure _ _ Measure.haar
      (f := fun n : normOneSubgroup F M[SQ] => fM (n : AdelicGroupPoints F M[SQ]))
      (hfm.comp measurable_subtype_coe) (fun c₁ hc₁ w => by
        have hc₂ : (c₁ : AdelicGroupPoints F M[SQ]) ∈
            rationalImage F ((low[SQ]).p (L[SQ, SR, hle])) := by
          obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hc₁
          exact ⟨q, rfl⟩
        exact hfinv _ hc₂ _)).symm
  exact h2.trans_le h1

set_option maxHeartbeats 1600000 in
/-- **Absolute convergence of the `R`-term of the Levi integral, in the coordinates of the
canonical family.** Let `R ⊆ Q` be standard parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`),
`φ`, `ψ ∈ 𝒜_Q`, `T` a truncation parameter for which every `φ' ∈ 𝒜_R` has the decay of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`), `β` a continuous
compactly supported weight and `λ` a parameter. Let `Γ` be a subgroup of `M_Q(F)` whose image in
`G(𝔸)` lies in `R(F)` and which contains the rational points of the parabolic subgroup `R ∩ M_Q`
of `M_Q`. Then there is `C ≥ 0` such that for every `ω` with `Re ⟨ω, α^∨⟩ < −C` for all simple
roots `α`, the function
`(k, m) ↦ β(y(m)) m^λ Λ^{T,R}φ(m k) conj(Λ^{T,R}ψ(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × Γ \ M_Q(𝔸)` for the quotient of any Haar measure `μ_M` on `M_Q(𝔸)`.

Proof: in the coordinates `m = b n` (`b ∈ A_Q`, `n ∈ M_Q(𝔸)¹`) the integrand is
`β(y(b)) b^λ` times the kernel of the pairing at `(n, b k)`
(`leviPairingKernel_positivePointMap_mul`); `b` stays in a compact set, on which the integral over
`n` is bounded by `exists_lintegral_leviPairingKernel_le`, and
`InducedInnerProductIntegrable.integrable_prod_discreteQuotient_of_positive_normOne` applies. -/
theorem exists_integrable_leviPairing_family [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ)
    (hle : Q[SR] ≤ Q[SQ]) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    (Γ : Subgroup (AdelicGroupPoints F M[SQ]))
    (hΓ : IsDiscrete (Γ : Set (AdelicGroupPoints F M[SQ])))
    (hΓ₁ : Γ ≤ rationalSubgroup F M[SQ])
    (hΓ₂ : ∀ g₀ ∈ Γ, map F M[SQ] G ι[SQ] g₀ ∈
      rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)))
    (hΓ₃ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])), g₀ ∈ Γ)
    (μM : Measure (AdelicGroupPoints F M[SQ])) (hμM : μM.IsHaarMeasure) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ])) {β : (Fin n → ℝ) → ℝ}
    (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F ((𝓕).P Q[SQ])) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
      Integrable (fun z : K × LeftCosetSpace Γ =>
        (β (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out))) : ℂ) *
          parameterPower F ((𝓕).P Q[SQ]) lam
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
              (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (LeftCosetSpace.discreteQuotientMeasure Γ hΓ μM)) := by
  classical
  have := hμM
  have hφc : Continuous φ := hφ.2.1.1
  have hψc : Continuous ψ := hψ.2.1.1
  have : IsAffineHom M[SQ].X.hom :=
    ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive.isAffineHom
  have ha : IsSplitComponent ((𝓕).a Q[SQ]) := ((𝓕).isCompatible Q[SQ]).splitComponent
  have hM : IsConnectedReductive M[SQ] := ((𝓕).isCompatible Q[SQ]).levi.isConnectedReductive
  obtain ⟨π', hπ'⟩ := (𝓕).exists_leviRetraction Q[SQ]
  -- the compact set of second variables of the kernel
  have hΩ := InducedInnerProductIntegrable.isCompact_image_tsupport_positiveCoordinates_mul
    (p := (𝓕).p Q[SQ]) e hM ha ha.1.1.1 hπ' hβs hK.isCompact
  obtain ⟨C, hC, hfinC⟩ := exists_lintegral_leviPairingKernel_le hG hi hν D hK hρ rho hsmooth hrho
    Kinf hSQ hRQ hle Tp hLG hφ hψ _ hΩ
  refine ⟨C, hC, fun ω hω => ?_⟩
  obtain ⟨Cfin, hCfin, hint⟩ := hfinC ω hω
  have hφU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hφ.1).2
  have hψU := fun S (hS : S ⊆ SR) =>
    (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ (hS.trans hRQ) hψ.1).2
  have hφP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hφ.1).1
  have hψP := (rationalParabolic_invariant_of_parabolicQuotient hG hi hν hSQ hRQ hψ.1).1
  have hle' : ∀ g₀ ∈ parabolicRationalNormOneSubgroup ((low[SQ]).p (L[SQ, SR, hle])),
      ((g₀ : normOneSubgroup F M[SQ]) : AdelicGroupPoints F M[SQ]) ∈ Γ := by
    intro g₀ hg₀
    refine hΓ₃ _ ?_
    obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hg₀
    exact ⟨q, rfl⟩
  exact InducedInnerProductIntegrable.integrable_weightedKernel e hM ha ha.1.1.1 hπ' hK.isCompact
    μM hβc hβs lam Γ hΓ hΓ₁ _ (isDiscrete_parabolicRationalNormOneSubgroup _) hle'
    (measurable_leviPairingKernel hG hi hν D hK hρ hRQ hSQ Tp ω hφc.measurable hψc.measurable
      hφU hψU)
    (fun g₀ hg₀ m g => by
      rw [map_mul]
      exact leviPairingKernel_rational_mul hG hi hν D hK hρ hRQ hSQ Tp ω hφP hψP (hΓ₂ g₀ hg₀) _ g)
    (fun b m g => leviPairingKernel_positivePointMap_mul hG hi hν D hK hρ hSQ hRQ Tp ω φ ψ b m g)
    Cfin hCfin
    (fun b hb k => hint _ (Set.mul_mem_mul ⟨b, subset_tsupport _ hb, rfl⟩ k.2))

/-! ### Convergence -/

set_option maxHeartbeats 1600000 in
/-- **Absolute convergence of the `R`-term of the Levi integral.** Let `R ⊆ Q` be standard
parabolic subgroups (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`), `φ`, `ψ ∈ 𝒜_Q`, `T` a truncation parameter for
which every `φ' ∈ 𝒜_R` has the decay of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (hypothesis `hLG`), `β` a continuous
compactly supported weight and `λ` a parameter. Then there is `C ≥ 0` such that for every `ω` with
`Re ⟨ω, α^∨⟩ < −C` for all simple roots `α`, the function
`(k, m) ↦ β(y(m)) m^λ Λ^{T,R}φ(m k) conj(Λ^{T,R}ψ(m k)) e^{ω(H_R(m) − H_Q(m))} τ_R^Q(H_0(m) − T)`
is integrable on `K × (R ∩ M_Q)(F) \ M_Q(𝔸)` for the quotient of any Haar measure `μ_M` on
`M_Q(𝔸)`.

The Levi component and the parabolic subgroup are the standard ones of a set `J` of characters
equal to the index set of `Q` in the canonical family, so that the statement applies to `J = SQ`;
the proof replaces `J` by that index set and applies `exists_integrable_leviPairing_family` to
`Γ = (R ∩ M_Q)(F)`. -/
theorem exists_integrable_leviPairing_of_eq [IsAffine G.X.left] {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hrho : IsClosedSubgroup rho) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {SQ SR : Finset Roots} (hSQ : SQ ⊆ simpleFinset ν hG hi) (hRQ : SR ⊆ SQ) (Tp : V T)
    (hLG : ∀ φ' : Points → ℂ, (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SR] φ' →
      ∀ Ω : Set Points, IsCompact Ω → ∀ (τ : ℝ) (S : Finset Roots),
        ratSpan (S : Set Roots) = ⊤ →
      ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ (a : intrinsicSubgroup F T) (R : ℝ), 0 ≤ R →
        (∀ χ ∈ S, |eval T χ (height hi hK hρ (positiveTorusMap F i a))| ≤ R) →
        (∀ β ∈ SR, τ ≤ eval T β (height hi hK hρ (positiveTorusMap F i a))) →
        ∀ c ∈ Ω, ‖relativeTruncation hG hi D hK hρ SR Tp φ' (positiveTorusMap F i a * c)‖ ≤
          B * Real.exp (r * R) *
            Real.exp (-(n : ℝ) * ∑ β ∈ SR, eval T β (height hi hK hρ (positiveTorusMap F i a))))
    {φ ψ : Points → ℂ} (hφ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ)
    (hψ : (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ)
    (J : Set Roots) (hJ : J = (Q[SQ]).val)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν J))) [μM.IsHaarMeasure] {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    {β : (Fin n → ℝ) → ℝ} (hβc : Continuous β) (hβs : HasCompactSupport β)
    (lam : ComplexCharacterParameter F (Standard.parabolicScheme i ν J)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
      Integrable (fun z : K × LeftCosetSpace
          (leviParabolicRationalSubgroup i ν (SR : Set Roots) J) =>
        (β (parameterCoordinates F _ e (characterLog F _
            (map F _ _ (Standard.leviToParabolic i ν J) z.2.out))) : ℂ) *
          parameterPower F _ lam (map F _ _ (Standard.leviToParabolic i ν J) z.2.out) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
            (map F _ G (Standard.parabolicHom i ν J)
              (map F _ _ (Standard.leviToParabolic i ν J) z.2.out)) (z.1 : Points))
        ((compactHaarProbability F G K hK.isCompact).prod
          (leviParabolicQuotientMeasure i ν (SR : Set Roots) J μM)) := by
  subst hJ
  have hle : Q[SR] ≤ Q[SQ] := by
    change (SR : Set Roots) ∩ Δ ⊆ (SQ : Set Roots) ∩ Δ
    exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr hRQ)
  have hΓ₂ : ∀ g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val,
      map F M[SQ] G ι[SQ] g₀ ∈
        rationalImage F (Standard.parabolicHom i ν (SR : Set Roots)) := by
    intro g₀ hg₀
    obtain ⟨w, hw, hwa⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hg₀).2)
    have h := (mem_parabolicRationalSubgroup_iff w).mp hw
    have hwa' : (w : Points) = map F M[SQ] G ι[SQ] g₀ := hwa
    rw [← hwa']
    exact h
  have hΓ₃ : ∀ g₀ ∈ rationalImage F ((low[SQ]).p (L[SQ, SR, hle])),
      g₀ ∈ leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val := by
    intro g₀ hg₀
    have hR := map_intrinsicParabolic_mem_rationalImage_standard hG hi hν hSQ hRQ hle hg₀
    refine Subgroup.mem_inf.mpr ⟨rationalImage_le_rationalSubgroup _ hg₀,
      Subgroup.mem_comap.mpr ?_⟩
    exact Subgroup.mem_map.mpr ⟨⟨_, rationalImage_le_rationalSubgroup _ hR⟩,
      (mem_parabolicRationalSubgroup_iff _).mpr hR, rfl⟩
  exact exists_integrable_leviPairing_family hG hi hν D hK hρ rho hsmooth hrho Kinf hSQ hRQ hle Tp
    hLG hφ hψ (leviParabolicRationalSubgroup i ν (SR : Set Roots) (Q[SQ]).val)
    (isDiscrete_leviParabolicRationalSubgroup i ν _ _) inf_le_left hΓ₂ hΓ₃ μM ‹μM.IsHaarMeasure› e
    hβc hβs lam

/-- Relative truncation rapid decay gives common absolute convergence of the weighted full-Levi
family `leviTwistedTruncatedInnerProduct` for finitely many pairs of forms. The truncation
threshold comes from `relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`. Taking an upper
bound `C` for the constants in `exists_integrable_leviPairing_of_eq` gives the common parameter
region `{ω : Re ⟨ω, α^∨⟩ < −C for all α ∈ Δ_0}`. -/
theorem leviTwistedTruncatedInnerProductCommonConvergence_of_rapidDecay
    (h : RelativeTruncationRapidDecayStatement) :
    LeviTwistedTruncatedInnerProductCommonConvergenceStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hKstd hKpos N d rho hsmooth hrho Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨c₀, hc₀⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay h hG hi hν D hρ
    hKmax hK₀ hKstd hKpos rho hsmooth hrho
  refine ⟨c₀, fun S μM hμM n e β hβc hβs x x' Tp hTp m m' φs ψs hφs hψs => ?_⟩
  have := hμM
  have hSQ : S.1 ⊆ simpleFinset ν hG hi := Finset.mem_powerset.mp S.2
  choose C hC0 hC using fun y : S.1.powerset × Fin m × Fin m' =>
    exists_integrable_leviPairing_of_eq hG hi hν D hK₀ hρ rho hsmooth hrho Kinf hSQ
      (Finset.mem_powerset.mp y.1.2) Tp
      (fun φ hφ => hc₀ y.1.1 ((Finset.mem_powerset.mp y.1.2).trans hSQ) φ hφ Tp hTp)
      (hφs y.2.1) (hψs y.2.2) (S.1 : Set (characterLattice T))
      (finsetIndex_val_eq hG hi hν hSQ).symm μM e hβc hβs (-(x + parameterConj F _ x'))
  obtain ⟨Cmax, hCmax⟩ := (Set.finite_range C).bddAbove
  refine ⟨negativeCorootParameters ν D (max Cmax 0),
    fun n e => isOpen_preimage_negativeCorootParameters hG hi D _ e,
    negativeCorootParameters_nonempty hG hi hν D _, fun ω hω a b SR hSR => ?_⟩
  have hle : C (⟨SR, hSR⟩, a, b) ≤ max Cmax 0 :=
    (hCmax ⟨(⟨SR, hSR⟩, a, b), rfl⟩).trans (le_max_left _ _)
  have hint := hC (⟨SR, hSR⟩, a, b) ω fun α => (hω α).trans_le (neg_le_neg hle)
  refine hint.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [leviTwistedPairingIntegrand, leviPairingKernel]
  ring

end Langlands.Global.ArthurTruncation
