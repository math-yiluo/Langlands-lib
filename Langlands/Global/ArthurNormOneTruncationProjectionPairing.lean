import Langlands.Global.ArthurNormOneTruncationSummand
import Langlands.Global.ArthurIwasawaTruncationRapidDecayProof
import Langlands.Global.ArthurTruncationIdempotenceProof
import Langlands.Global.ArthurTruncationSelfAdjointProof
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.AdelicEisensteinGrowthBound
import Langlands.Global.AdelicIntertwiningModerateGrowthProof

/-! # The projection pairing on the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped Classical CategoryTheory.MonObj ComplexConjugate Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme RealTorusSpace AdelicGroupPoints ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions RepresentationGrowth AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "R" => rationalSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "μ" => normOneRationalQuotientHaarMeasure F G
local notation "Δ" => simpleFinset ν hG hi

omit [LocallyOfFiniteType G.X.hom] in
private theorem exists_siegel_representative (q : Q)
    {C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅)}
    {T₁ : V T} (hcover : IsSiegelCovering hG hi hK hρ C T₁) :
    ∃ x : H, LeftCosetSpace.mk Γ x = q ∧
      x.val ∈ siegelSet hi hK hρ C Δ T₁ := by
  let g : H := q.out
  have hg : g.val ∈
      (parabolicRationalImage (Standard.parabolicHom i ν (Δ : Set (characterLattice T))) : Set A) *
        siegelSet hi hK hρ C Δ T₁ :=
    (hcover Δ (Finset.mem_powerset.mpr (subset_refl Δ))).symm ▸ Set.mem_univ _
  obtain ⟨a, ha, y, hy, hay⟩ := Set.mem_mul.mp hg
  obtain ⟨aR, -, rfl⟩ := ha
  have hy₁ : y ∈ H :=
    ((normOneSubgroup F G).mul_mem_cancel_left
      (rationalSubgroup_le_normOneSubgroup F G aR.property)).mp
      (hay.symm ▸ g.property)
  let a₁ : H := ⟨aR.val, rationalSubgroup_le_normOneSubgroup F G aR.property⟩
  let y₁ : H := ⟨y, hy₁⟩
  let aΓ : Γ := ⟨a₁, (mem_rationalNormOneSubgroup_iff_val a₁).mpr aR.property⟩
  exact ⟨y₁, (LeftCosetSpace.mk_subgroup_mul Γ aΓ y₁).symm.trans
    ((congrArg (LeftCosetSpace.mk Γ) (Subtype.ext hay)).trans (Quotient.out_eq q)), hy⟩

include hν in
private theorem rapidlyDecreasing_on_representatives {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) {test : A → ℂ} (htest : IsRapidlyDecreasing hG hi hK hρ rho test) :
    ∀ r : ℝ, 0 ≤ r → ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Q, ∃ x : H,
      LeftCosetSpace.mk Γ x = q ∧ ‖test x.val‖ * adelicHeight F G rho x.val ^ r ≤ B := by
  obtain ⟨C, T₁, hC, hcover⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  intro r _
  let n : ℕ := ⌈r⌉₊
  let d : ℝ := (N : ℝ) ^ (∑ v : InfinitePlace F, v.mult)
  have hd : 0 ≤ d := pow_nonneg (Nat.cast_nonneg _) _
  obtain ⟨B, hB⟩ := htest C hC T₁ n
  refine ⟨d ^ n * max B 0, mul_nonneg (pow_nonneg hd _) (le_max_right _ _), fun q => ?_⟩
  obtain ⟨x, hx, hxC⟩ := exists_siegel_representative hG hi hK hρ q hcover
  let S := adelicSourceNorm F G rho x.val
  have hS : 0 < S := adelicSourceNorm_pos F G rho hN x.val
  have h := hB x.val hxC x.property
  change ‖test x.val‖ ≤ B * S ^ (-(n : ℝ)) at h
  rw [Real.rpow_neg hS.le, Real.rpow_natCast, ← div_eq_mul_inv] at h
  refine ⟨x, hx, ?_⟩
  calc
    _ ≤ ‖test x.val‖ * adelicHeight F G rho x.val ^ n := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (one_le_adelicHeight F G rho hN _) (Nat.le_ceil r)) (norm_nonneg _)
    _ = d ^ n * (‖test x.val‖ * S ^ n) := by
      rw [adelicHeight_eq_scalar_mul_sourceNorm, mul_pow]
      change ‖test x.val‖ * (d ^ n * S ^ n) = _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((le_div_iff₀ (pow_pos hS n)).mp h).trans (le_max_left _ _)) (pow_nonneg hd _)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem isLocallyBoundedInvariant_evaluate (f : FinitePlotSmoothRationalFunctions F G) :
    IsLocallyBoundedInvariant R (evaluate F G f.val) := by
  have hφc : Continuous (evaluate F G f.val) := f.val.property
  refine ⟨hφc.measurable, ?_, ?_⟩
  · intro C hC
    obtain ⟨M, hM⟩ := (hC.image hφc.norm).bddAbove
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  · rintro a ⟨b, hb⟩ x
    rw [← hb]
    exact f.val.val.property b x

include hν in
/-- When the adelic group is trivial, self-adjointness against the (then compactly supported)
truncation of the first function and idempotence give the pointwise identity. -/
private theorem exists_truncation_projection_of_subsingleton [Subsingleton A] :
    ∃ c : ℝ, ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
    ∀ φ ψ : A → ℂ, IsLocallyBoundedInvariant R φ → IsLocallyBoundedInvariant R ψ →
    ∀ x : A, truncation hG hi D hK hρ Tp φ x * conj (truncation hG hi D hK hρ Tp ψ x) =
      truncation hG hi D hK hρ Tp φ x * conj (ψ x) := by
  obtain ⟨cI, hidem⟩ := iwasawaTruncationIdempotent F G T i ν hG hi hν D K hK hρ
  obtain ⟨cA, hadj⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cI cA, fun Tp hTp φ ψ hφ hψ x => ?_⟩
  let test := truncation hG hi D hK hρ Tp φ
  have hidem' : truncation hG hi D hK hρ Tp test = test :=
    (hidem Tp (fun α hα => (le_max_left _ _).trans_lt (hTp α hα)) φ hφ).2
  obtain ⟨-, -, heq⟩ := (hadj Tp (fun α hα => (le_max_right _ _).trans_lt (hTp α hα))).2 ψ test
    hψ (continuous_of_const fun _ _ => congrArg test (Subsingleton.elim _ _))
    (fun _ _ _ => congrArg test (Subsingleton.elim _ _))
    ⟨Set.univ, Set.subsingleton_of_subsingleton.isCompact,
      fun _ _ => ⟨1, (rationalSubgroup F G).one_mem, Set.mem_univ _⟩⟩
  let μG := rationalQuotientHaarMeasure F G
  have : IsFiniteMeasure μG := by
    unfold μG rationalQuotientHaarMeasure LeftCosetSpace.haarQuotientMeasure
      LeftCosetSpace.discreteQuotientMeasure LeftCosetSpace.quotientMeasure
    infer_instance
  have hne : μG.real Set.univ ≠ 0 :=
    (ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (rationalQuotientHaarMeasure_ne_zero F G))
      (measure_ne_top _ _)).ne'
  have hconst (h : A → ℂ) : ∫ y : RationalQuotient F G, h y.out ∂μG = μG.real Set.univ • h x := by
    rw [show (fun y : RationalQuotient F G => h y.out) = fun _ => h x from
      funext fun y => congrArg h (Subsingleton.elim _ _)]
    exact integral_const _
  have h₁ := hconst (fun y => truncation hG hi D hK hρ Tp ψ y * conj (test y))
  have h₂ := hconst (fun y => ψ y * conj (truncation hG hi D hK hρ Tp test y))
  have hpt : truncation hG hi D hK hρ Tp ψ x * conj (test x) = ψ x * conj (test x) := by
    have := smul_right_injective ℂ hne (h₁.symm.trans (heq.trans h₂))
    simpa only [hidem'] using this
  have hc := congrArg conj hpt
  simp only [map_mul, Complex.conj_conj] at hc
  change test x * conj (truncation hG hi D hK hρ Tp ψ x) = test x * conj (ψ x)
  rw [mul_comm, hc, mul_comm]

set_option maxHeartbeats 1300000 in
include hν in
/-- For a compact Iwasawa subgroup, pairing the truncation of a smooth input, of uniform moderate
growth when the matrix size is positive, with a locally bounded moderate-growth function gives the
same integral before and after truncating the second function. Both products are integrable on
the norm-one quotient. For matrix size zero the adelic group is trivial. -/
theorem exists_truncation_projectionPairing {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hs : SmoothOfRelativeDimension d G.X.hom) (hClosed : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
    ∀ f : FinitePlotSmoothRationalFunctions F G,
    (0 < N → HasAdelicUniformModerateGrowth F G rho hs
      (adelicDifferentialCommutator_of_smooth F G hs) f) →
    ∀ ψ : A → ℂ, IsLocallyBoundedInvariant R ψ → HasModerateGrowthFunction F G rho ψ →
    let test := truncation hG hi D hK hρ Tp (evaluate F G f.val)
    let both (q : Q) := test q.out.val * conj (truncation hG hi D hK hρ Tp ψ q.out.val)
    let one (q : Q) := test q.out.val * conj (ψ q.out.val)
    Integrable both μ ∧ Integrable one μ ∧ ∫ q, both q ∂μ = ∫ q, one q ∂μ := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    let : Subsingleton A := subsingleton_adelicGroupPoints_of_closed_zeroMatrix rho hClosed
    obtain ⟨c, hc⟩ := exists_truncation_projection_of_subsingleton hG hi hν D hK hρ
    refine ⟨c, fun Tp hTp f _ ψ hψ _ => ?_⟩
    intro test both one
    let : IsFiniteMeasure μ :=
      isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
    have heq : both = one := funext fun q =>
      hc Tp hTp _ ψ (isLocallyBoundedInvariant_evaluate f) hψ q.out.val
    have hone : one = fun _ => one (LeftCosetSpace.mk Γ 1) := funext fun q =>
      congrArg one ((Quotient.out_eq q).symm.trans
        (congrArg (LeftCosetSpace.mk Γ) (Subtype.ext (Subsingleton.elim _ _))))
    have hint : Integrable one μ := hone ▸ integrable_const _
    exact ⟨heq ▸ hint, hint, by rw [heq]⟩
  obtain ⟨cR, hrapid⟩ := iwasawaTruncationRapidDecay F G T i ν hG hi hν D K hK hρ rho hs hN hClosed
  obtain ⟨cI, hidem⟩ := iwasawaTruncationIdempotent F G T i ν hG hi hν D K hK hρ
  obtain ⟨cA, hadj⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK hρ
  refine ⟨max cR (max cI cA), fun Tp hTp f hf ψ hψ hψGrowth => ?_⟩
  replace hf := hf hN
  intro test both one
  let φ := evaluate F G f.val
  have hφ : IsLocallyBoundedInvariant R φ := isLocallyBoundedInvariant_evaluate f
  have htest : IsLocallyBoundedInvariant R test :=
    ((hadj Tp (fun α hα => ((le_max_right cI cA).trans (le_max_right cR _)).trans_lt
      (hTp α hα))).1 φ hφ).1
  have hDecay := rapidlyDecreasing_on_representatives hG hi hν hK hρ rho hN
    (hrapid Tp (fun α hα => (le_max_left cR _).trans_lt (hTp α hα)) f hf)
  have hzero := (hidem Tp (fun α hα => ((le_max_left cI cA).trans (le_max_right cR _)).trans_lt
    (hTp α hα)) φ hφ).1
  let : IsFiniteMeasure μ := isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  have hinv (a : H) (ha : a ∈ Γ) (x : H) :
      test (a * x).val * conj (ψ (a * x).val) = test x.val * conj (ψ x.val) := by
    have haR := (mem_rationalNormOneSubgroup_iff_val a).mp ha
    change test (a.val * x.val) * conj (ψ (a.val * x.val)) = _
    rw [htest.2.2 _ haR, hψ.2.2 _ haR]
  have hm : Measurable one := LeftCosetSpace.measurable_out_of_invariant_complex Γ
    ((htest.1.comp continuous_subtype_val.measurable).mul
      (Complex.continuous_conj.measurable.comp (hψ.1.comp continuous_subtype_val.measurable))) hinv
  obtain ⟨r, hr, hB⟩ := RepresentationGrowth.HasModerateGrowthFunction.exists_compact_mul_le_height hψGrowth
  obtain ⟨B, hB0, hψB⟩ := hB {1} isCompact_singleton
  obtain ⟨M, -, hM⟩ := hDecay r hr
  have hOne : Integrable one μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable (B * M) (ae_of_all _ fun q => ?_)
    obtain ⟨x, hx, hMx⟩ := hM q
    have hψx := hψB x.val 1 (Set.mem_singleton _)
    rw [mul_one, adelicHeightAtLeastOne_eq hN] at hψx
    rw [← hx]
    change ‖test (LeftCosetSpace.mk Γ x).out.val * conj (ψ (LeftCosetSpace.mk Γ x).out.val)‖ ≤ _
    rw [show test (LeftCosetSpace.mk Γ x).out.val * conj (ψ (LeftCosetSpace.mk Γ x).out.val) =
      test x.val * conj (ψ x.val) from
      LeftCosetSpace.apply_out_mk Γ (f := fun y : H => test y.val * conj (ψ y.val)) hinv x,
      norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖test x.val‖ * (B * adelicHeight F G rho x.val ^ r) :=
        mul_le_mul_of_nonneg_left hψx (norm_nonneg _)
      _ = B * (‖test x.val‖ * adelicHeight F G rho x.val ^ r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMx hB0.le
  have hroots : (Δ : Set (characterLattice T)) = simpleRelativeRoots i ν := by
    ext α
    exact mem_simpleFinset hG hi
  let term (J : Finset (characterLattice T)) (q : Q) :=
    test q.out.val * conj (∑' j : ParabolicRationalCosets F
      (Standard.parabolicHom i ν (J : Set (characterLattice T))),
        Idempotence.cutoffKernel hG hi D hK hρ (J : Set (characterLattice T)) Tp ψ
          ((j.out : R).val * q.out.val))
  let sign (J : Finset (characterLattice T)) : ℂ := (-1 : ℂ) ^ ((Δ).card - J.card)
  let signed (J : Finset (characterLattice T)) (q : Q) := conj (sign J) * term J q
  have htop : signed Δ = one := by
    funext q
    have hsum : (∑' j : ParabolicRationalCosets F (Standard.parabolicHom i ν (Δ : Set (characterLattice T))),
        Idempotence.cutoffKernel hG hi D hK hρ (Δ : Set (characterLattice T)) Tp ψ
          ((j.out : R).val * q.out.val)) = ψ q.out.val := by
      rw [hroots]
      exact tsum_cutoffKernel_full_eq hG hi hν D hK hρ Tp hψ.2.2 q.out.val
    simp only [signed, sign, Nat.sub_self, pow_zero, map_one, one_mul, term, hsum, one]
  have hproper (J : Finset (characterLattice T)) (hJ : J ∈ (Δ).powerset) (hne : J ≠ Δ) :
      Integrable (signed J) μ ∧ ∫ q, signed J q ∂μ = 0 := by
    have hsub := Finset.mem_powerset.mp hJ
    obtain ⟨α, hα, hnα⟩ := Finset.not_subset.mp
      (fun h => hne (Finset.Subset.antisymm hsub h))
    have hα' := (mem_simpleFinset hG hi).mp hα
    have hzero' (x : A) (hx : chamberCutoff hG hi D hK hρ (J : Set (characterLattice T)) Tp x ≠ 0) :
        constantTerm F i ν (J : Set (characterLattice T)) test x = 0 := by
      apply hzero J hJ x
      refine ⟨α, hα', hnα, ?_⟩
      have hpos : ∀ a ∈ simpleRelativeRoots i ν \ (J : Set (characterLattice T)),
          0 < ArthurRelative.weight hG hi ν D (simpleRelativeRoots i ν) a (height hi hK hρ x - Tp) := by
        by_contra h
        apply hx
        simp only [chamberCutoff, ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl, ite_eq_right h,
          Int.cast_zero]
      exact hpos α ⟨hα', hnα⟩
    have hJ' : (J : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν :=
      fun α hα => (mem_simpleFinset hG hi).mp (hsub hα)
    obtain ⟨hint, hz⟩ := integrable_cutoffSummand_and_integral_eq_zero hG hi hν D hK hρ hJ' Tp
      rho hN hClosed hψ hψGrowth htest inferInstance hDecay hzero'
    exact ⟨hint.const_mul _, by
      change ∫ q, conj (sign J) * term J q ∂μ = 0
      rw [integral_const_mul, show ∫ q, term J q ∂μ = 0 from hz, mul_zero]⟩
  have hwrite : both = fun q => ∑ J ∈ (Δ).powerset, signed J q := by
    funext q
    change test q.out.val * conj (∑ J ∈ (Δ).powerset, sign J *
      ∑' j : ParabolicRationalCosets F (Standard.parabolicHom i ν (J : Set (characterLattice T))),
        Idempotence.cutoffKernel hG hi D hK hρ (J : Set (characterLattice T)) Tp ψ
          ((j.out : R).val * q.out.val)) = _
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J _
    rw [map_mul]
    exact mul_left_comm _ _ _
  have hInt (J : Finset (characterLattice T)) (hJ : J ∈ (Δ).powerset) :
      Integrable (signed J) μ := by
    by_cases h : J = Δ
    · rw [h, htop]
      exact hOne
    · exact (hproper J hJ h).1
  refine ⟨hwrite.symm ▸ integrable_finsetSum _ hInt, hOne, ?_⟩
  rw [hwrite, integral_finsetSum _ hInt, Finset.sum_eq_single Δ]
  · rw [htop]
  · exact fun J hJ hne => (hproper J hJ hne).2
  · exact fun h => (h (Finset.mem_powerset.mpr (subset_refl Δ))).elim

end Langlands.Global.ArthurTruncation
