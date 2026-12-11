import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundStatement
import Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.HoweFinitenessProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalDensityProof
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierBoundStatement
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.Representation.Hecke.TestFunction

/-!
# Harish-Chandra's Corollary 6.2 from Theorem 6.1

Harish-Chandra's Remark 4.5 and Corollary 6.2: once `|η|^{1/2} μ̂_O` is known to be locally
bounded for every regular orbit `O` (Theorem 6.1), the proof of Theorem 4.4 shows that
`|η|^{1/2} T̂` is locally bounded for every `T ∈ J(ω)`, `ω` compact. This module carries out
that derivation for the Lie algebra `A` of the unit group of a finite-dimensional semisimple
algebra: `lieAlgebraFourierBoundReduction` proves `LieAlgebraFourierBoundReductionStatement`,
the implication from `RegularOrbitalFourierBoundStatement` to
`LieAlgebraFourierBoundStatement`. It does not prove Theorem 6.1. The other inputs of
Harish-Chandra's proof of Theorem 4.4 enter through their proofs: Howe's finiteness theorem
`lieAlgebraHoweFiniteness`, the density of regular orbital integrals
`lieAlgebraRegularOrbitalDensity` (Theorem 3.1) and the existence of `G`-domains
`lieAlgebraConjugationDomain` (Lemma 4.3), combined by
`FourierRegularityReduction.exists_mem_span_regularOrbitals_eq` (Corollary 4.2).

The steps (in the namespace `FourierBoundReduction`):

* `WeightedBoundedOnCompacts w Θ`: `‖Θ‖ w` is bounded on every compact set; it is stable under
  sums and scalar multiples for a nonnegative weight `w`;
* `exists_boundedDensity_of_mem_span`: the Fourier transform of a finite linear combination of
  regular orbital distributions is a locally integrable function `Θ` with `|η|^{1/2} Θ` bounded
  on compact sets (Theorem 6.1 for each term);
* `exists_boundedDensity_of_cosets`: local densities on the cosets of a compact open subgroup,
  each with weighted bounds on compact sets, glue to one global density with weighted bounds on
  compact sets;
* `lieAlgebraFourierBoundReduction`: on the test functions supported in a coset `P` of a compact
  open subgroup, contained in a compact open subgroup `M`, the Fourier transforms are invariant
  under the annihilator of `M`, so `T̂` agrees there with the Fourier transform of a combination
  of regular orbital distributions; the resulting densities are glued.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), §4, printed pp. 30–32: Corollary 4.2, Lemma 4.3, the proof of
Theorem 4.4 and Remark 4.5; §6, printed p. 38: Theorem 6.1 and Corollary 6.2.
-/

noncomputable section

open MeasureTheory Function Topology

namespace Langlands.HarmonicAnalysis

open UnitConjugation QuotientIntegration

universe u v

/-- Harish-Chandra's derivation of Corollary 6.2 from Theorem 6.1 (Remark 4.5), for the unit
groups of finite-dimensional semisimple algebras: the local boundedness of `|η|^{1/2} μ̂_O` for
regular orbits `O` implies that of `|η|^{1/2} T̂` for the distributions `T` in `J(ω)`. -/
def LieAlgebraFourierBoundReductionStatement.{u', v'} : Prop :=
  RegularOrbitalFourierBoundStatement.{u', v'} → LieAlgebraFourierBoundStatement.{u', v'}

namespace FourierBoundReduction

open FourierRegularityReduction
open Langlands.Whittaker.BruhatCompatibleSupport (clopenCutoff clopenCutoff_apply_of_mem clopenCutoff_apply_of_notMem)

section Weight

variable {A : Type*} [TopologicalSpace A]

/-- `‖Θ‖ w` is bounded on every compact set: for every compact `K` there is `C` with
`‖Θ Y‖ w(Y) ≤ C` for all `Y ∈ K`. -/
def WeightedBoundedOnCompacts (w : A → ℝ) (Θ : A → ℂ) : Prop :=
  ∀ K : Set A, IsCompact K → ∃ C : ℝ, ∀ Y ∈ K, ‖Θ Y‖ * w Y ≤ C

/-- Representation by a locally integrable density bounded on compact sets after
multiplying its norm by the given weight. -/
def HasWeightedDensity [MeasurableSpace A] (μ : Measure A) (w : A → ℝ) (T : Distribution A) : Prop :=
  ∃ Θ : A → ℂ, LocallyIntegrable Θ μ ∧ (∀ f : SchwartzBruhat A, T f = ∫ Y, Θ Y * f Y ∂μ) ∧
    WeightedBoundedOnCompacts w Θ

theorem weightedBoundedOnCompacts_zero (w : A → ℝ) : WeightedBoundedOnCompacts w 0 :=
  fun _ _ => ⟨0, fun Y _ => by simp⟩

theorem WeightedBoundedOnCompacts.add {w : A → ℝ} (hw : ∀ Y, 0 ≤ w Y) {Θ₁ Θ₂ : A → ℂ}
    (h₁ : WeightedBoundedOnCompacts w Θ₁) (h₂ : WeightedBoundedOnCompacts w Θ₂) :
    WeightedBoundedOnCompacts w (Θ₁ + Θ₂) := by
  intro K hK
  obtain ⟨C₁, hC₁⟩ := h₁ K hK
  obtain ⟨C₂, hC₂⟩ := h₂ K hK
  refine ⟨C₁ + C₂, fun Y hY => ?_⟩
  calc ‖(Θ₁ + Θ₂) Y‖ * w Y ≤ (‖Θ₁ Y‖ + ‖Θ₂ Y‖) * w Y :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw Y)
    _ = ‖Θ₁ Y‖ * w Y + ‖Θ₂ Y‖ * w Y := add_mul _ _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ Y hY) (hC₂ Y hY)

theorem WeightedBoundedOnCompacts.smul {w : A → ℝ} {Θ : A → ℂ}
    (h : WeightedBoundedOnCompacts w Θ) (c : ℂ) : WeightedBoundedOnCompacts w (c • Θ) := by
  intro K hK
  obtain ⟨C, hC⟩ := h K hK
  refine ⟨‖c‖ * C, fun Y hY => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC Y hY) (norm_nonneg c)

end Weight

section Cosets

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- A coset of a compact subgroup is compact. -/
theorem isCompact_coset (L₀ : AddSubgroup A) (hL₀c : IsCompact (L₀ : Set A)) (q : A ⧸ L₀) :
    IsCompact ((QuotientAddGroup.mk : A → A ⧸ L₀) ⁻¹' {q}) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  have h : (QuotientAddGroup.mk : A → A ⧸ L₀) ⁻¹' {(a : A ⧸ L₀)} =
      (fun t => a + t) '' (L₀ : Set A) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
    rw [eq_comm, QuotientAddGroup.eq]
    constructor
    · intro hy
      exact ⟨-a + y, hy, by abel⟩
    · rintro ⟨t, ht, rfl⟩
      simpa using ht
  rw [h]
  exact hL₀c.image (continuous_const.add continuous_id)

/-- A coset of an open subgroup is clopen. -/
theorem isClopen_coset (L₀ : AddSubgroup A) (hL₀o : IsOpen (L₀ : Set A)) (q : A ⧸ L₀) :
    IsClopen ((QuotientAddGroup.mk : A → A ⧸ L₀) ⁻¹' {q}) := by
  have := QuotientAddGroup.discreteTopology hL₀o
  exact (isClopen_discrete {q}).preimage QuotientAddGroup.continuous_mk

omit [AddCommGroup A] [IsTopologicalAddGroup A] in
/-- The support of a clopen cutoff lies in the support of the function and in the clopen set. -/
theorem support_clopenCutoff_subset {V : Set A} (hV : IsClopen V) (f : SchwartzBruhat A) :
    support (clopenCutoff hV f : A → ℂ) ⊆ support (f : A → ℂ) ∩ V := by
  intro x hx
  by_cases hxV : x ∈ V
  · exact ⟨fun h => hx ((clopenCutoff_apply_of_mem hV f hxV).trans h), hxV⟩
  · exact False.elim (hx (clopenCutoff_apply_of_notMem hV f hxV))

variable [T2Space A] [MeasurableSpace A] [BorelSpace A]

/-- **Gluing over cosets.** Let `L₀` be a compact open subgroup. If on each coset `P` of `L₀`
the distribution `Φ` agrees, on the test functions supported in `P`, with a locally integrable
function `θ_P` such that `‖θ_P‖ w` is bounded on compact sets, then `Φ` is given by one locally
integrable function `Θ` (equal to `θ_P` on `P`) such that `‖Θ‖ w` is bounded on compact sets. -/
theorem exists_boundedDensity_of_cosets (μ : Measure A) (L₀ : AddSubgroup A)
    (hL₀o : IsOpen (L₀ : Set A)) (hL₀c : IsCompact (L₀ : Set A)) (w : A → ℝ)
    (Φ : Distribution A)
    (hloc : ∀ q : A ⧸ L₀, ∃ θ : A → ℂ, LocallyIntegrable θ μ ∧
      (∀ f : SchwartzBruhat A,
        support (f : A → ℂ) ⊆ (QuotientAddGroup.mk : A → A ⧸ L₀) ⁻¹' {q} →
          Φ f = ∫ Y, θ Y * f Y ∂μ) ∧
      WeightedBoundedOnCompacts w θ) :
    ∃ Θ : A → ℂ, LocallyIntegrable Θ μ ∧ (∀ f : SchwartzBruhat A, Φ f = ∫ Y, Θ Y * f Y ∂μ) ∧
      WeightedBoundedOnCompacts w Θ := by
  classical
  choose θ hθi hθe hθb using hloc
  have := QuotientAddGroup.discreteTopology hL₀o
  let P : A ⧸ L₀ → Set A := fun q => (QuotientAddGroup.mk : A → A ⧸ L₀) ⁻¹' {q}
  have hP : ∀ q, IsClopen (P q) := isClopen_coset L₀ hL₀o
  have hPc : ∀ q, IsCompact (P q) := isCompact_coset L₀ hL₀c
  have hmemP : ∀ Y : A, Y ∈ P (Y : A ⧸ L₀) := fun Y => Set.mem_singleton _
  let Θ : A → ℂ := fun Y => θ (Y : A ⧸ L₀) Y
  have hΘ : ∀ q, ∀ Y ∈ P q, Θ Y = θ q Y := by
    intro q Y hY
    have hY' : (Y : A ⧸ L₀) = q := hY
    show θ (Y : A ⧸ L₀) Y = θ q Y
    rw [hY']
  have hΘi : LocallyIntegrable Θ μ := by
    intro x
    refine ⟨P (x : A ⧸ L₀), (hP _).isOpen.mem_nhds (hmemP x), ?_⟩
    exact ((hθi _).integrableOn_isCompact (hPc _)).congr_fun
      (fun Y hY => (hΘ _ Y hY).symm) (hP _).isOpen.measurableSet
  have hint : ∀ f : SchwartzBruhat A, Integrable (fun Y => Θ Y * f Y) μ := fun f => by
    have h := hΘi.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
    simpa only [smul_eq_mul] using h
  have key : ∀ (s : Finset (A ⧸ L₀)) (g : SchwartzBruhat A),
      support (g : A → ℂ) ⊆ ⋃ q ∈ s, P q → Φ g = ∫ Y, Θ Y * g Y ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro g hg
      have h : g = 0 := Hecke.TestFunction.ext fun x => by
        by_contra hx
        have hx' := hg (show x ∈ support (g : A → ℂ) from hx)
        simp at hx'
      rw [h, map_zero]
      simp
    | insert i s _ ih =>
      intro g hg
      let g₁ := clopenCutoff (hP i) g
      let g₂ := clopenCutoff ((hP i).compl) g
      have hpt : ∀ Y, g Y = g₁ Y + g₂ Y := by
        intro Y
        by_cases hY : Y ∈ P i
        · rw [clopenCutoff_apply_of_mem (hP i) g hY,
            clopenCutoff_apply_of_notMem (hP i).compl g (not_not_intro hY), add_zero]
        · rw [clopenCutoff_apply_of_notMem (hP i) g hY,
            clopenCutoff_apply_of_mem (hP i).compl g hY, zero_add]
      have hSum : g = g₁ + g₂ := Hecke.TestFunction.ext hpt
      have h₁ : Φ g₁ = ∫ Y, Θ Y * g₁ Y ∂μ := by
        rw [hθe i g₁ (fun _ hx => (support_clopenCutoff_subset _ _ hx).2)]
        congr 1
        funext Y
        by_cases hY : Y ∈ P i
        · rw [hΘ i Y hY]
        · rw [clopenCutoff_apply_of_notMem (hP i) g hY, mul_zero, mul_zero]
      have h₂ : Φ g₂ = ∫ Y, Θ Y * g₂ Y ∂μ := by
        apply ih g₂
        intro x hx
        obtain ⟨hxg, hxi⟩ := support_clopenCutoff_subset (hP i).compl g hx
        have hu := hg hxg
        rw [Finset.set_biUnion_insert] at hu
        exact hu.resolve_left hxi
      calc Φ g = Φ g₁ + Φ g₂ := by rw [← map_add, ← hSum]
        _ = ∫ Y, Θ Y * g₁ Y ∂μ + ∫ Y, Θ Y * g₂ Y ∂μ := by rw [h₁, h₂]
        _ = ∫ Y, Θ Y * g Y ∂μ := by
          rw [← integral_add (hint g₁) (hint g₂)]
          congr 1
          funext Y
          rw [hpt Y, mul_add]
  refine ⟨Θ, hΘi, fun f => ?_, ?_⟩
  · have hfin : ((QuotientAddGroup.mk : A → A ⧸ L₀) '' support (f : A → ℂ)).Finite :=
      ((Hecke.TestFunction.isCompact_support f).image
        QuotientAddGroup.continuous_mk).finite_of_discrete
    refine key hfin.toFinset f fun Y hY => ?_
    exact Set.mem_biUnion (hfin.mem_toFinset.2 ⟨Y, hY, rfl⟩) (hmemP Y)
  · intro K hK
    have hfin : ((QuotientAddGroup.mk : A → A ⧸ L₀) '' K).Finite :=
      (hK.image QuotientAddGroup.continuous_mk).finite_of_discrete
    choose C hC using fun q => hθb q K hK
    refine ⟨∑ q ∈ hfin.toFinset, |C q|, fun Y hY => ?_⟩
    calc ‖Θ Y‖ * w Y = ‖θ (Y : A ⧸ L₀) Y‖ * w Y := rfl
      _ ≤ C (Y : A ⧸ L₀) := hC _ Y hY
      _ ≤ |C (Y : A ⧸ L₀)| := le_abs_self _
      _ ≤ ∑ q ∈ hfin.toFinset, |C q| :=
        Finset.single_le_sum (f := fun q => |C q|) (fun q _ => abs_nonneg (C q))
          (hfin.mem_toFinset.2 ⟨Y, hY, rfl⟩)

end Cosets

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] [MeasurableSpace A] [BorelSpace A]

local notation "wη" => fun Y : A => Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Y))

omit [CharZero F] [IsSemisimpleRing A] in
private theorem boundedDensity_of_mem_span
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) {D : Set A}
    (hP3 : ∀ R ∈ regularOrbitals F D, HasWeightedDensity μ.measure wη
      (distributionFourier ψ hB.isSymm hB.nondegenerate μ R))
    {R : Distribution A}
    (hR : R ∈ Submodule.span ℂ (regularOrbitals F D)) :
    HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ R) := by
  have := t2Space_of_finiteDimensional F A
  have hw : ∀ Y : A,
      0 ≤ Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Y)) :=
    fun Y => Real.sqrt_nonneg _
  induction hR using Submodule.span_induction with
  | mem R hR => exact hP3 R hR
  | zero =>
    exact ⟨0, locallyIntegrable_zero, fun f => by simp, weightedBoundedOnCompacts_zero _⟩
  | add R₁ R₂ _ _ ih₁ ih₂ =>
    obtain ⟨Θ₁, h₁, e₁, b₁⟩ := ih₁
    obtain ⟨Θ₂, h₂, e₂, b₂⟩ := ih₂
    refine ⟨Θ₁ + Θ₂, h₁.add h₂, fun f => ?_, b₁.add hw b₂⟩
    have i₁ := h₁.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
    have i₂ := h₂.integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
    simp only [smul_eq_mul] at i₁ i₂
    rw [map_add, LinearMap.add_apply, e₁, e₂, ← integral_add i₁ i₂]
    congr 1
    funext Y
    simp only [Pi.add_apply, add_mul]
  | smul c R _ ih =>
    obtain ⟨Θ, h, e, b⟩ := ih
    refine ⟨c • Θ, h.smul c, fun f => ?_, b.smul c⟩
    rw [map_smul, LinearMap.smul_apply, e, smul_eq_mul, ← integral_const_mul]
    congr 1
    funext Y
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **Harish-Chandra's Theorem 6.1, applied to a combination.** The Fourier transform of a
finite linear combination of orbital distributions of regular elements is a locally integrable
function `Θ` such that `|η|^{1/2} Θ` is bounded on every compact set. -/
theorem exists_boundedDensity_of_mem_span
    (hP3 : RegularOrbitalFourierBoundStatement.{u, v})
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) {D : Set A} {R : Distribution A}
    (hR : R ∈ Submodule.span ℂ (regularOrbitals F D)) :
    ∃ Θ : A → ℂ, LocallyIntegrable Θ μ.measure ∧ (∀ f : SchwartzBruhat A,
      distributionFourier ψ hB.isSymm hB.nondegenerate μ R f = ∫ Y, Θ Y * f Y ∂μ.measure) ∧
      WeightedBoundedOnCompacts wη Θ := by
  apply boundedDensity_of_mem_span F ψ B hB μ _ hR
  rintro R ⟨X, hX, -, _, _, μG, _, μH, _, _, ν, hcompat, hconv, rfl⟩
  exact hP3 F A ψ B hB μ X hX μG μH ν hcompat hconv

open FourierRegularityReduction in
/-- The passage from regular orbitals to invariant distributions supported in a compact
saturation for a single algebra and fixed Fourier data. -/
def InvariantFourierBoundForStatement (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A) : Prop :=
  have := ‹IsSemisimpleRing A›;
  have := ‹CharZero F›;
  (∀ (D : Set A) (R : Distribution A), R ∈ regularOrbitals F D →
    HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ R)) →
  ∀ (ω : Set A), IsCompact ω → ∀ T ∈ invariantSupportedIn ω,
    HasWeightedDensity μ.measure wη (distributionFourier ψ hB.isSymm hB.nondegenerate μ T)

open FourierRegularityReduction in
theorem invariantFourierBoundFor (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B) (μ : AdditiveHaarMeasure A) :
    InvariantFourierBoundForStatement F ψ B hB μ := by
  intro hP3 ω hω T hT
  have := IsModuleTopology.isTopologicalAddGroup F A
  have := t2Space_of_finiteDimensional F A
  have := compactOpenExhaustion_of_finiteDimensional F A
  obtain ⟨ω₀, hω₀, D, hD, hinv, hωD, hDω₀⟩ := lieAlgebraConjugationDomain F A ω hω
  let he := isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate
  obtain ⟨L₀, hL₀c, hL₀o, -⟩ :=
    CompactOpenExhaustion.exists_superset (∅ : Set A) isCompact_empty
  refine exists_boundedDensity_of_cosets μ.measure L₀ hL₀o hL₀c _
    (distributionFourier ψ hB.isSymm hB.nondegenerate μ T) fun q => ?_
  obtain ⟨M, hMc, -, hPM⟩ :=
    CompactOpenExhaustion.exists_superset _ (isCompact_coset L₀ hL₀c q)
  have hL : IsOpen (he.annihilator (M : Set A) : Set A) := he.isOpen_annihilator hMc
  obtain ⟨R, hR, hTR⟩ := exists_mem_span_regularOrbitals_eq F lieAlgebraHoweFiniteness
    lieAlgebraRegularOrbitalDensity hω₀ hD hinv hωD hDω₀ (he.annihilator (M : Set A)) hL T hT
  obtain ⟨θ, hθ, hRθ, hθb⟩ := boundedDensity_of_mem_span F ψ B hB μ (hP3 D) hR
  refine ⟨θ, hθ, fun f hf => ?_, hθb⟩
  have hinvf : ∀ t ∈ he.annihilator (M : Set A), ∀ X : A,
      pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f (X + t) =
        pairingFourierSB ψ hB.isSymm hB.nondegenerate μ f X :=
    fun t ht X => bicharacterFourierSB_annihilatorInvariant μ.measure he M f (hf.trans hPM) t ht X
  rw [distributionFourier_apply, hTR _ hinvf, ← distributionFourier_apply, hRθ f]

end LocalField

section FourierInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]

/-- A weighted density for the double Fourier transform gives a weighted density
for the original distribution when the weight is invariant under negation. -/
theorem hasWeightedDensity_of_fourier_fourier (ψ : UnitaryAdditiveCharacter F)
    {B : LinearMap.BilinForm F V} (hs : B.IsSymm) (hn : B.Nondegenerate)
    (μ : AdditiveHaarMeasure V) (w : V → ℝ) (hw : ∀ y, w (-y) = w y)
    (T : Distribution V)
    (h : HasWeightedDensity μ.measure w
      (distributionFourier ψ hs hn μ (distributionFourier ψ hs hn μ T))) :
    HasWeightedDensity μ.measure w T := by
  have : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup F V
  have : LocallyCompactSpace V := locallyCompactSpace_of_finiteDimensional F V
  have : SecondCountableTopology V := secondCountableTopology_of_finiteDimensional F V
  have : CompactOpenExhaustion V := compactOpenExhaustion_of_finiteDimensional F V
  let e := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let c : ℂ := (bicharacterFourierConstant μ.measure (pairingCharacter ψ B) : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr
    (bicharacterFourierConstant_pos μ.measure (pairingCharacter ψ B)).ne'
  let N := Homeomorph.neg V
  let H := pairingFourierSB ψ hs hn μ
  have hH (f : SchwartzBruhat V) : H (H f) = c • Hecke.TestFunction.pullback N f := by
    ext y
    exact bicharacterFourier_bicharacterFourier_eq e μ.measure f.property y
  have hN : MeasurePreserving N μ.measure μ.measure := Measure.measurePreserving_neg μ.measure
  obtain ⟨θ, hθ, hEq, hb⟩ := h
  have hθN : LocallyIntegrable (θ ∘ N) μ.measure :=
    (locallyIntegrable_map_homeomorph N).mp (by rwa [hN.map_eq])
  have hbN : WeightedBoundedOnCompacts w (θ ∘ N) := by
    intro K hK
    obtain ⟨M, hM⟩ := hb (N '' K) (hK.image N.continuous)
    refine ⟨M, fun y hy => ?_⟩
    have h := hM (N y) (Set.mem_image_of_mem N hy)
    change ‖θ (-y)‖ * w (-y) ≤ M at h
    change ‖θ (-y)‖ * w y ≤ M
    simpa only [hw] using h
  refine ⟨c⁻¹ • (θ ∘ N), hθN.smul _, fun f => ?_, hbN.smul _⟩
  have heq := hEq (Hecke.TestFunction.pullback N f)
  change T (H (H (Hecke.TestFunction.pullback N f))) =
    ∫ y, θ y * f (N y) ∂μ.measure at heq
  have hNN : Hecke.TestFunction.pullback N (Hecke.TestFunction.pullback N f) = f := by
    ext y
    change f (- -y) = f y
    rw [neg_neg]
  rw [hH, hNN, map_smul, smul_eq_mul] at heq
  calc
    T f = c⁻¹ * ∫ y, θ y * f (N y) ∂μ.measure := by
      rw [← heq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = _ := by
      rw [← hN.integral_comp N.measurableEmbedding (fun y => θ y * f (N y)), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change c⁻¹ * (θ (-y) * f (- -y)) = (c⁻¹ * θ (-y)) * f y
      rw [neg_neg, mul_assoc]

end FourierInversion

end FourierBoundReduction

open FourierRegularityReduction FourierBoundReduction

/-- **Harish-Chandra's Corollary 6.2 from Theorem 6.1.** The local boundedness of
`|η|^{1/2} μ̂_O` for regular orbits `O` implies `LieAlgebraFourierBoundStatement`. -/
theorem lieAlgebraFourierBoundReduction : LieAlgebraFourierBoundReductionStatement.{u, v} := by
  intro hP3 F _ _ _ _ _ A _ _ _ _ _ _ _ _
  have := IsModuleTopology.isTopologicalRing F A
  intro ψ B hB μ ω hω T hT
  let : MeasurableSpace Aˣ := borel Aˣ
  have : BorelSpace Aˣ := ⟨rfl⟩
  refine invariantFourierBoundFor F ψ B hB μ ?_ ω hω T hT
  rintro D R ⟨X, hX, -, _, _, μG, _, μH, _, _, ν, hcompat, hconv, rfl⟩
  exact hP3 F A ψ B hB μ X hX μG μH ν hcompat hconv

end Langlands.HarmonicAnalysis
