import Langlands.Representation.Archimedean.CompactEquivariantSections
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeNonvanishingStatement
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeKeyLemma
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeSeparation
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeMultipliers

/-!
# Nonvanishing of the scalar opposite integral

For open-chamber Langlands data `(P, σ, ν)` some `K`-finite smooth vector `F` of the normalized
induction and some `K ∩ M`-finite vector `z` have `∫_{N̄} ⟪z, F(n̄)⟫ dn̄ ≠ 0`
(`temperedOppositeNonvanishing_of_majorant`). The integrals converge by the Harish-Chandra
majorant on `N̄` (`OppositeRadicalXiMajorantStatement`).

The proof fixes one vector and varies a multiplier.

* A nonzero continuous covariant section of the compact picture exists
  (`Archimedean.exists_compactFiniteCovariantSection`), so the Harish-Chandra space, which is
  dense, is nonzero; translating by `K` gives a Harish-Chandra vector `x₀` whose representative
  `F₀` has `z := F₀(1) ≠ 0`, and `z` is `K ∩ M`-finite.
* `a(n̄) = ⟪z, F₀(n̄)⟫` is continuous and integrable on `N̄` with `a(1) = ‖z‖² > 0`. Since
  `n̄ ↦ n̄ Z_G(A) N` is injective into the compact space `G ⧸ Z_G(A) N`, a continuous `h` on this
  quotient has `Re ∫ h(n̄ Z_G(A) N) a(n̄) dn̄ > 0` (`exists_integral_comp_mul_pos`).
* The multiplier `h` is a right `K ∩ M`-invariant function on `K`; approximate it uniformly by a
  right invariant `ψ` with finite-dimensional span of left translates. The integral
  `I(ψ) = ∫ ψ(k(n̄)) a(n̄) dn̄` depends continuously on `ψ` in the uniform norm, so `I(ψ) ≠ 0`.
* Multiplication by `ψ` (`ParabolicPair.inductionMul`) maps `x₀` to a `K`-finite vector, hence a
  Harish-Chandra vector, whose representative is `F(g) = ψ(k(g)) F₀(g)`; thus
  `∫ ⟪z, F(n̄)⟫ dn̄ = I(ψ) ≠ 0`.

This argument replaces the analytic estimate of Wallach 1988, §5.3.1(2), printed pp. 144–145, and
Borel–Wallach 2000, IV.4.4(2), printed p. 84, which take `F` supported near the open cell.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Langlands.Analysis Langlands.CompactRepresentativeWeights FiniteVectors
open scoped InnerProductSpace

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Vectors

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- For an irreducible `σ`, the space of the normalized induction is nonzero: the continuous
covariant section of `Archimedean.exists_compactFiniteCovariantSection` is nonzero. -/
theorem exists_ne_zero_normalizedInductionSpace (hσ : σ.IsIrreducible) :
    ∃ x : P.normalizedInductionSpace σ ν, x ≠ 0 := by
  have : Nontrivial σ.Space := hσ.1
  obtain ⟨w, hw⟩ := exists_ne (0 : σ.Space)
  have : T2Space G := R.t2Space
  obtain ⟨s, hsc, hs1, hcov, -⟩ := Langlands.Archimedean.exists_compactFiniteCovariantSection
    P.zeroLeviCompactInclusion P.continuous_zeroLeviCompactInclusion
    P.zeroLevi.maximalCompactHaar (σ.action.comp P.zeroLevi.maximalCompact.subtype)
    (continuous_action_leviCompact σ) w R.maximalCompactHaar
    (fun c c' h => Subtype.ext (Subtype.ext (by have := congrArg Subtype.val h; exact this))) hw
  let ψ : C(R.maximalCompact, σ.Space) := ⟨s, hsc⟩
  have hψ : P.IsCompactCovariant σ ψ := fun k m hk hm => hcov k (toLeviCompact P ⟨m, hk⟩ hm)
  refine ⟨P.compactPictureVector ν hψ, fun h0 => hs1 ?_⟩
  have h1 : ContinuousMap.toLp (E := σ.Space) 2 R.maximalCompactHaar ℂ ψ =
      ContinuousMap.toLp (E := σ.Space) 2 R.maximalCompactHaar ℂ 0 := by
    rw [map_zero]
    exact congrArg Subtype.val h0
  have h2 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar h1
  exact congrArg (fun f : C(R.maximalCompact, σ.Space) => f 1) h2

variable (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
  P.normalizedInductionSmooth σ ν)

/-- A smooth vector of the normalized induction vanishing on `K` vanishes. -/
theorem eq_zero_of_apply_compact_eq_zero {F : P.normalizedInductionSmooth σ ν}
    (hF : ∀ k : R.maximalCompact, F.1 k = 0) : F = 0 := by
  refine Subtype.ext (funext fun g => ?_)
  rw [← P.compactPart_mul_inducingPart g,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν F.2, hF, map_zero]
  rfl

/-- **A Harish-Chandra vector with nonzero value at the identity.** -/
theorem exists_represent_one_ne_zero (hσ : σ.IsIrreducible)
    (hE : ∀ a, P.normalizedInductionEmbed σ ν (represent a) =
      (a : (P.normalizedInduction σ ν).toFrechet.Space))
    (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a)) :
    ∃ x₀ : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet, (represent x₀).1 1 ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne_zero_normalizedInductionSpace (P := P) (ν := ν) hσ
  obtain ⟨x, hxHC, hx0⟩ :=
    (dense_harishChandraSpace R (P.normalizedInduction σ ν).toFrechet).exists_mem_open
      isOpen_compl_singleton ⟨v, hv⟩
  let a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet := ⟨x, hxHC⟩
  have hk : ∃ k : R.maximalCompact, (represent a).1 k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx0
    have h0 := eq_zero_of_apply_compact_eq_zero hall
    have h1 := hE a
    rw [h0, map_zero] at h1
    exact h1.symm
  obtain ⟨k, hk⟩ := hk
  exact ⟨harishChandraKAction R _ k⁻¹ a, by rwa [← apply_compact_eq represent hK a k]⟩

/-- **Multiplication by a left-finite right invariant function preserves Harish-Chandra
vectors.** The translate `k · (ψ x)` is `(ψ(k⁻¹ ·)) (k · x)`
(`ParabolicPair.normalizedInductionRep_compact_inductionMul`), so the `K`-span of `ψ x` lies in
the image of the product of the two finite-dimensional `K`-spans. -/
theorem inductionMul_mem_harishChandraSpace (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    {ψ : C(R.maximalCompact, ℂ)} (hψ : ψ ∈ P.compactInvariant)
    (hψf : IsFiniteVector leftRegular ψ) {x : (P.normalizedInduction σ ν).toFrechet.Space}
    (hx : x ∈ harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    (ParabolicPair.inductionMul σ ν ν ⟨ψ, hψ⟩ x : (P.normalizedInduction σ ν).toFrechet.Space) ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet := by
  have hadm := (HilbertRepresentation.isAdmissibleLC_iff _ R.maximalCompact).mpr
    (ParabolicPair.isAdmissible_normalizedInduction_of_isIrreducible (P := P) σ ν
      (isUnitary_of_tempered hσ) hσ.1)
  rw [harishChandraSpace_eq_kFiniteVectors R _ hadm] at hx ⊢
  let x' : P.normalizedInductionSpace σ ν := x
  have hx' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      P.normalizedInductionRep σ ν (k : G) x')) := hx
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      P.normalizedInductionRep σ ν (k : G) (ParabolicPair.inductionMul σ ν ν ⟨ψ, hψ⟩ x')))
  let Bm : P.compactInvariant →ₗ[ℂ] P.normalizedInductionSpace σ ν →ₗ[ℂ]
      P.normalizedInductionSpace σ ν :=
    (ContinuousLinearMap.coeLM ℂ).comp (ParabolicPair.inductionMul σ ν ν)
  let W₁ : Submodule ℂ P.compactInvariant := Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    (⟨ParabolicPair.compactLeftTranslate k ψ,
      ParabolicPair.compactLeftTranslate_mem_compactInvariant k hψ⟩ : P.compactInvariant))
  have hW₁ : FiniteDimensional ℂ W₁ := by
    have hmap : W₁.map P.compactInvariant.subtype = FiniteVectors.orbitSpan leftRegular ψ := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    have : FiniteDimensional ℂ (W₁.map P.compactInvariant.subtype) := by
      rw [hmap]
      exact hψf
    exact LinearEquiv.finiteDimensional
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W₁).symm
  let W₂ : Submodule ℂ (P.normalizedInductionSpace σ ν) :=
    Submodule.span ℂ (Set.range fun k : R.maximalCompact => P.normalizedInductionRep σ ν (k : G) x')
  have hle : Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      P.normalizedInductionRep σ ν (k : G) (ParabolicPair.inductionMul σ ν ν ⟨ψ, hψ⟩ x')) ≤
        Submodule.map₂ Bm W₁ W₂ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    show P.normalizedInductionRep σ ν (k : G) (ParabolicPair.inductionMul σ ν ν ⟨ψ, hψ⟩ x') ∈ _
    rw [ParabolicPair.normalizedInductionRep_compact_inductionMul ν ν k ⟨ψ, hψ⟩ x']
    exact Submodule.apply_mem_map₂ Bm (Submodule.subset_span ⟨k, rfl⟩)
      (Submodule.subset_span ⟨k, rfl⟩)
  have hfg : (Submodule.map₂ Bm W₁ W₂).FG :=
    (Module.Finite.iff_fg.mp hW₁).map₂ Bm (Module.Finite.iff_fg.mp hx')
  have : FiniteDimensional ℂ (Submodule.map₂ Bm W₁ W₂) := Module.Finite.iff_fg.mpr hfg
  exact Submodule.finiteDimensional_of_le hle

/-- **The representative of a product**: if the class of `y` is `ψ` times the class of `x₀`,
then `F_y(g) = ψ(k(g)) F_{x₀}(g)` for the `K`-component `k(g)` of `g`. -/
theorem represent_apply_of_eq_inductionMul
    (hE : ∀ a, P.normalizedInductionEmbed σ ν (represent a) =
      (a : (P.normalizedInduction σ ν).toFrechet.Space))
    {ψ : C(R.maximalCompact, ℂ)} (hψ : ψ ∈ P.compactInvariant)
    (x₀ y : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hy : (y : (P.normalizedInduction σ ν).toFrechet.Space) =
      ParabolicPair.inductionMul σ ν ν ⟨ψ, hψ⟩ (x₀ : (P.normalizedInduction σ ν).toFrechet.Space))
    (g : G) : (represent y).1 g = ψ (P.compactPart g) • (represent x₀).1 g := by
  have e1 : P.normalizedInductionEmbed σ ν (represent y) =
      P.compactPictureVector ν (ParabolicPair.isCompactCovariant_smul hψ
        (ParabolicPair.isCompactCovariant_normalizedInductionCompactRestriction
          (represent x₀))) := by
    rw [hE y, hy, ← hE x₀, ParabolicPair.normalizedInductionEmbed_eq_compactPictureVector,
      ParabolicPair.inductionMul_compactPictureVector]
  rw [ParabolicPair.normalizedInductionEmbed_eq_compactPictureVector] at e1
  have hL := congrArg Subtype.val e1
  have hC := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) R.maximalCompactHaar hL
  have hk : ∀ k : R.maximalCompact, (represent y).1 k = ψ k • (represent x₀).1 k :=
    fun k => congrArg (fun f : C(R.maximalCompact, σ.Space) => f k) hC
  rw [← P.compactPart_mul_inducingPart g,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν (represent y).2,
    P.apply_mul_inducing_of_mem_normalizedInductionSmooth σ ν (represent x₀).2, hk, map_smul,
    P.compactPart_mul_inducingPart g]

end Vectors

section Main

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}

/-- The integral `∫ ψ(k(n̄)) a(n̄) dn̄` moves by at most `‖ψ - φ‖ ∫ ‖a‖` when the multiplier `ψ`
is replaced by `φ`. -/
theorem norm_integral_compactPart_sub_le {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {ι : X → G} (hι : Continuous ι)
    {a : X → ℂ} (ha : Integrable a μ) {φ ψ : C(R.maximalCompact, ℂ)}
    (hφ : Continuous fun g : G => φ (P.compactPart g))
    (hψ : Continuous fun g : G => ψ (P.compactPart g)) :
    ‖(∫ x, ψ (P.compactPart (ι x)) * a x ∂μ) - ∫ x, φ (P.compactPart (ι x)) * a x ∂μ‖ ≤
      ‖ψ - φ‖ * ∫ x, ‖a x‖ ∂μ := by
  have hint : ∀ {χ : C(R.maximalCompact, ℂ)}, Continuous (fun g : G => χ (P.compactPart g)) →
      Integrable (fun x => χ (P.compactPart (ι x)) * a x) μ := fun {χ} hχ =>
    ha.bdd_mul (c := ‖χ‖) (hχ.comp hι).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => χ.norm_coe_le_norm _)
  rw [← integral_sub (hint hψ) (hint hφ), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ha.norm.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((ψ - φ).norm_coe_le_norm _) (norm_nonneg _)

/-- **Nonvanishing of the scalar opposite integral**, from the Harish-Chandra majorant on the
opposite radical. -/
theorem temperedOppositeNonvanishing_of_majorant (R : RealReductiveGroup 𝔸 G)
    (hB : OppositeRadicalXiMajorantStatement R) :
    TemperedOppositeNonvanishingStatement.{u, v, w} R := by
  intro hR P σ ν hL N μ hμ
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  obtain ⟨hσ, hν0⟩ := hL
  have hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H →
      0 < realPart P ν H :=
    fun α hα H hH => hν0 α hα H hH
  have : T2Space G := R.t2Space
  have : LocallyCompactSpace G := R.locallyCompactSpace
  have : SecondCountableTopology G := R.secondCountableTopology
  have : LocallyCompactSpace N := (isClosed_coverNbar P).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  obtain ⟨represent, hE, hK, -⟩ := normalizedInductionSmoothComparison.{u, v, w} 𝔸 G R P σ ν
  obtain ⟨x₀, hx₀⟩ := exists_represent_one_ne_zero represent hσ.1 hE hK
  set z : σ.Space := (represent x₀).1 1 with hzdef
  have hz : z ∈ leviFinite P σ :=
    valueSpace_le_leviFinite represent hK x₀
      (apply_mem_valueSpace represent hK (mem_orbitSpan_self x₀) 1)
  -- the scalar function `a(n̄) = ⟪z, F₀(n̄)⟫`
  let a : N → ℂ := fun n => ⟪z, (represent x₀).1 (n : G)⟫_ℂ
  have ha : Continuous a := by
    simpa only [one_mul] using continuous_inner_apply_mul (represent x₀).2 z 1
  have hai : Integrable a μ := by
    simpa only [one_mul] using
      integrable_inner_apply_mul represent hR hσ hB hν hK (mem_orbitSpan_self x₀) hz μ 1
  have ha1 : 0 < (a 1).re := by
    have h := (re_inner_self_pos (𝕜 := ℂ) (x := z)).mpr hx₀
    exact h
  have : μ.Regular := by
    obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : N)
    exact Measure.regular_of_isMulLeftInvariant hK ⟨1, mem_interior_iff_mem_nhds.mpr hK1⟩
      hK.measure_lt_top.ne
  -- a separating multiplier on `G ⧸ Z_G(A) N`
  obtain ⟨h, -, hpos⟩ := exists_integral_comp_mul_pos (μ := μ) (continuous_mk_coverNbar P)
    (injective_mk_coverNbar P) (Complex.continuous_re.comp ha) hai.re (x₀ := 1) ha1
  let φ : C(R.maximalCompact, ℂ) := quotientLift P h
  have hφ : φ ∈ P.compactInvariant := quotientLift_mem_compactInvariant h
  have hφc : Continuous fun g : G => φ (P.compactPart g) :=
    continuous_apply_compactPart hφ φ.continuous
  let I : C(R.maximalCompact, ℂ) → ℂ := fun χ => ∫ n, χ (P.compactPart (n : G)) * a n ∂μ
  have hIφ : 0 < (I φ).re := by
    have hint : Integrable (fun n : N => φ (P.compactPart (n : G)) * a n) μ :=
      hai.bdd_mul (c := ‖φ‖) (hφc.comp continuous_subtype_val).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => φ.norm_coe_le_norm _)
    have h1 : (I φ).re = ∫ n, h (QuotientGroup.mk (n : G)) * (a n).re ∂μ := by
      change RCLike.re (∫ n, φ (P.compactPart (n : G)) * a n ∂μ) = _
      rw [← integral_re hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
      change (φ (P.compactPart (n : G)) * a n).re = _
      rw [quotientLift_compactPart, Complex.re_ofReal_mul]
    rw [h1]
    exact hpos
  set S : ℝ := ∫ n, ‖a n‖ ∂μ with hS
  have hS0 : 0 ≤ S := integral_nonneg fun n => norm_nonneg _
  set δ : ℝ := (I φ).re / (S + 1) with hδ
  have hδ0 : 0 < δ := div_pos hIφ (by linarith)
  obtain ⟨ψ, hψ, hψf, hψφ⟩ := exists_finite_compactInvariant_near P hφ hδ0
  have hψc : Continuous fun g : G => ψ (P.compactPart g) :=
    continuous_apply_compactPart hψ ψ.continuous
  have hIψ : I ψ ≠ 0 := by
    intro h0
    have hle := norm_integral_compactPart_sub_le (μ := μ) continuous_subtype_val hai hφc hψc
    change ‖I ψ - I φ‖ ≤ _ at hle
    rw [h0, zero_sub, norm_neg] at hle
    have h2 : ‖ψ - φ‖ * S ≤ δ * S := mul_le_mul_of_nonneg_right hψφ.le hS0
    have h3 : δ * S < (I φ).re := by
      have : δ * (S + 1) = (I φ).re := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have h4 : (I φ).re ≤ ‖I φ‖ := Complex.re_le_norm _
    linarith
  -- the vector `ψ · x₀`
  let y : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet :=
    ⟨ParabolicPair.inductionMul σ ν ν ⟨ψ, hψ⟩ (x₀ : (P.normalizedInduction σ ν).toFrechet.Space),
      inductionMul_mem_harishChandraSpace hσ hψ hψf x₀.2⟩
  refine ⟨represent y, z, by rw [hE y]; exact y.2, (mem_leviFinite_iff P σ z).1 hz, ?_⟩
  have hF : ∀ n : N, ⟪z, (represent y).1 (n : G)⟫_ℂ = ψ (P.compactPart (n : G)) * a n := by
    intro n
    rw [represent_apply_of_eq_inductionMul represent hE hψ x₀ y rfl, inner_smul_right]
  simp_rw [hF]
  exact hIψ

end Main

end Langlands.RealReductive.TemperedOpposite
