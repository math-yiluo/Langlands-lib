import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialJetInduction
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialIntegralSmoothness
import Langlands.Covering.KazhdanPatterson.KPComplexPartialIntertwiningJetStep
import Langlands.Covering.KazhdanPatterson.KPComplexPartialPlaceRestriction
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceRootWeights
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceSimpleNormalization
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatInversionComparison
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningConvergence
import Langlands.Covering.KazhdanPatterson.KPRealPartialIntertwiningJetStep
import Langlands.Covering.KazhdanPatterson.KPStarArchimedeanGridSection
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Normalized joint archimedean jet continuation -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2600000

namespace Langlands.KazhdanPatterson

open Filter NumberField Set TopologicalSpace _root_.MeasureTheory
open Langlands.Analysis Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical ContDiff Manifold Matrix.Norms.Operator RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "H" => Fin r → ℂ
local notation "I" => ArchimedeanPlaceIndex K
local notation "VR" => {v : NumberField.InfinitePlace K // v.IsReal}
local notation "VC" => {v : NumberField.InfinitePlace K // v.IsComplex}
local notation "qR" v:max => (Sum.inl v : I)
local notation "qC" v:max => (Sum.inr v : I)
local notation "Scal" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "Jet" => compactTestJetSpace (F := ℂ)

set_option quotPrecheck true

/-- The reciprocal factor of the root Hecke character at a chosen archimedean place. -/
def kpArchimedeanHeckeRootFactor (n : ℕ) (χ : Fin r → Fin r → HeckeCharacter K)
    (q : I) (i j : Fin r) (ν : H) : ℂ :=
  let z := (n : ℂ) * (ν i - ν j)
  match q with
  | .inl v => (realCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)).lFactor.denominator z
  | .inr v => (complexCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)).lFactor.denominator z

theorem kpArchimedeanHeckeRootFactor_real_eq (n : ℕ) (χ : Fin r → Fin r → HeckeCharacter K)
    (v : VR) (i j : Fin r) (d : RealCharacterData)
    (hd : IsRealCharacterPresentation v.property ((χ i j).infiniteComponent v.val) d) (ν : H) :
    kpArchimedeanHeckeRootFactor n χ (qR v) i j ν = d.lFactor.denominator ((n : ℂ) * (ν i - ν j)) := by
  let d₀ := realCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)
  let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal v.property
  have h₀ := isRealCharacterPresentation_realCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)
  have he (z : ℝˣ) : (d₀.character z : ℂ) = d.character z := by
    let y := Units.map e.symm.toMonoidHom z
    have hy : Units.map e.toMonoidHom y = z := Units.ext (e.apply_symm_apply _)
    rw [← hy]
    exact congrArg Units.val ((h₀ y).trans (hd y).symm)
  change d₀.lFactor.denominator _ = _
  simpa only [add_zero] using realCharacterData_lFactor_denominator_eq_of_twist
    (d := d) (d' := d₀) (a := 0) (fun z => by simp [he z]) ((n : ℂ) * (ν i - ν j))

theorem kpArchimedeanHeckeRootFactor_complex_eq (n : ℕ) (χ : Fin r → Fin r → HeckeCharacter K)
    (v : VC) (i j : Fin r) (d : ComplexCharacterData)
    (hd : IsComplexCharacterPresentation v.property ((χ i j).infiniteComponent v.val) d) (ν : H) :
    kpArchimedeanHeckeRootFactor n χ (qC v) i j ν = d.lFactor.denominator ((n : ℂ) * (ν i - ν j)) := by
  let d₀ := complexCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex v.property
  have h₀ := isComplexCharacterPresentation_complexCompletionCharacterData v.property ((χ i j).infiniteComponent v.val)
  have he (z : ℂˣ) : (d₀.character z : ℂ) = d.character z := by
    let y := Units.map e.symm.toMonoidHom z
    have hy : Units.map e.toMonoidHom y = z := Units.ext (e.apply_symm_apply _)
    rw [← hy]
    exact congrArg Units.val ((h₀ y).trans (hd y).symm)
  change d₀.lFactor.denominator _ = _
  simpa only [add_zero] using complexCharacterData_lFactor_denominator_eq_of_twist
    (d := d) (d' := d₀) (a := 0) (fun z => by simp [he z]) ((n : ℂ) * (ν i - ν j))

private theorem root_lt_of_adjacent_step {i j : Fin r} (hij : j.val = i.val + 1) (t : W)
    (hlen : permutationInversionCount r (Equiv.swap i j * t) =
      permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r t) : t.symm i < t.symm j := by
  have h : (t.symm i, t.symm j) ∈ permutationInversions r (Equiv.swap i j * t) := by
    rw [(permutationInversions_mul_of_length_additive _ _ hlen).1]
    have hp : (i, j) ∈ permutationInversions r (Equiv.swap i j) := by
      rw [permutationInversions_adjacentSwap hij.symm]
      exact Finset.mem_singleton_self _
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨(i, j), hp, rfl⟩))
  exact ((mem_permutationInversions_iff _ _ _).mp h).1

private theorem strict_dominance_of_convergence {l : Fin r → ℝ} {ν : H} (hν : ν ∈ kpEisensteinConvergenceSet l)
    {i j : Fin r} (hij : i < j) : l j + (ν j).re < l i + (ν i).re := by
  have h : IsKPEisensteinDominant (fun k => l k + (ν k).re) := hν
  have := h.one_lt_sub hij
  linarith

private theorem parameter_mapsTo_strip {n : ℕ} [NeZero n] {l : Fin r → ℝ} {i j : Fin r} (hij : i < j)
    {δ : H → ℂ} (hδ : ∀ ν, (δ ν).re = (l i + (ν i).re) - (l j + (ν j).re)) :
    MapsTo δ (kpArchimedeanPartialIntertwiningStrip n l) {z | -1 < z.re} := by
  intro ν hν
  have h := hν i j hij
  change -1 < (δ ν).re
  by_contra! hle
  have hscaled := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)
  rw [hδ] at hscaled
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  linarith

private theorem exists_compact_cutoff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (L : Set X) (hL : IsCompact L) :
    ∃ (Kx : Compacts X) (ψ : X → ℂ), ContDiff ℝ ∞ ψ ∧
      (∀ x ∉ (Kx : Set X), ψ x = 0) ∧ ∀ x ∈ L, ψ x = 1 := by
  obtain ⟨ρ, hρ⟩ := hL.isBounded.subset_ball (0 : X)
  obtain ⟨f, hf, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) Metric.isOpen_ball hL.isClosed hρ
  refine ⟨⟨Metric.closedBall 0 ρ, isCompact_closedBall _ _⟩, fun a => (f a : ℂ),
    Complex.ofRealCLM.contDiff.comp hf, ?_, ?_⟩
  · intro a ha
    have hfa : f a = 0 := by
      by_contra hne
      apply ha (Metric.ball_subset_closedBall _)
      rw [← hsupport]
      exact hne
    simp [hfa]
  · intro a ha
    simp [(hone a).mp ha]

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (hA : ∀ a : A, a ^ n = 1)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (c : ℤ) (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p
local notation "Q" q:max => (P q).coveredFactorProjection p
local notation "M" => kpPowerCenterPreimage D c
local notation "mB" => kpPowerCenterPreimage_le_borelPreimage D c
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "Pure" g:max => AdelicGL.finite K r (p g) = 1
local notation "Arg" => kpPartialArchimedeanInversionArgument D hA
local notation "Intg" => kpPartialArchimedeanInversionIntegral D hA
local notation "MF" => kpPartialArchimedeanInversionMeasure

set_option quotPrecheck true

private local instance : TopologicalSpace E := D.adelicTopology

include σ hσ in
private theorem integrable_flatPartialArchimedeanKernel {ε : A →* ℂˣ} {ξ : M →* ℂˣ}
    {l : Fin r → ℝ} {f : E → ℂ}
    (hξ : IsKPEisensteinCharacter D c σ ε ξ) (hl : IsKPEisensteinExponent D c ξ l)
    (hf : f ∈ borelInducedFunctions p U M mB ξ) {ν : H} (hν : ν ∈ kpEisensteinConvergenceSet l)
    (S : Finset I) (w : I → W) (b : ∀ q : I, V q)
    (hb : ∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹) (g : E) (hg : Pure g) :
    Integrable (fun x => flatBorelFamily p f ν (Arg S w b x * g)) (MF S w) := by
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hfν := flatBorelFamily_mem_kpPowerCenterInducedFunctions D c hOpen hπ hA σ hσ hf ν
  obtain ⟨B, _, hB⟩ := kpPowerCenterInduced_archimedeanSphericalBound D hA hOpen hπ c σ hσ
    (hξ.twist D c hOpen hπ hσ ν) (hl.twist D c ν) hfν
  exact integrable_kpPartialArchimedeanInversionIntegrand D hA hp (fun i => l i + (ν i).re)
    (fun _ _ hij => strict_dominance_of_convergence hν hij) hfν.1 hB S w b hb g hg

omit [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension] in
private theorem shorter_projection (S : Finset I) (w : I → W) (b : ∀ q : I, V q)
    (hb : ∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹) {q : I} (hq : q ∈ S)
    (t τ : W) (hw : w q = τ * t) (b₁ : V q) (hb₁ : (Q q) b₁ = (permutation r (Scal q) τ)⁻¹) :
    let w' := Function.update w q t
    let b' := Function.update b q (b q * b₁⁻¹)
    ∀ z ∈ S, (Q z) (b' z) = (permutation r (Scal z) (w' z))⁻¹ := by
  intro w' b' z hz
  by_cases he : z = q
  · subst z
    rw [show b' q = b q * b₁⁻¹ from Function.update_self _ _ _, show w' q = t from Function.update_self _ _ _,
      map_mul, map_inv, hb q hq, hw, map_mul, mul_inv_rev, hb₁, inv_inv, inv_mul_cancel_right]
  · rw [show b' z = b z from Function.update_of_ne he _ _, show w' z = w z from Function.update_of_ne he _ _]
    exact hb z hz

include σ hσ in
private theorem real_partial_induction_step (hζ : (primitiveRoots n K).Nonempty)
    {ε : A →* ℂˣ} {ξ : M →* ℂˣ} {l : Fin r → ℝ} {f : E → ℂ}
    (hξ : IsKPEisensteinCharacter D c σ ε ξ) (hl : IsKPEisensteinExponent D c ξ l)
    (hf : f ∈ borelInducedFunctions p U M mB ξ)
    (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ξ i j (χ i j))
    (S : Finset I) (w : I → W) (b : ∀ q : I, V q)
    (hb : ∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹)
    (v : VR) (hq : qR v ∈ S) {i j : Fin r} (hij : j.val = i.val + 1) (t : W)
    (hw : w (qR v) = Equiv.swap i j * t)
    (hlen : permutationInversionCount r (Equiv.swap i j * t) =
      permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r t) :
    ∃ b₁ : V (qR v), (Q (qR v)) b₁ = (permutation r ℝ (Equiv.swap i j))⁻¹ ∧
      (HasKPPartialArchimedeanJetContinuation D hA l (kpArchimedeanHeckeRootFactor n χ) f S
        (Function.update w (qR v) t) (Function.update b (qR v) (b (qR v) * b₁⁻¹)) →
       HasKPPartialArchimedeanJetContinuation D hA l (kpArchimedeanHeckeRootFactor n χ) f S w b) := by
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  let q := qR v
  let τ := Equiv.swap i j
  let P₀ : ArchimedeanPlaceModel K ℝ := .ofIsReal v.property
  let R := kpArchimedeanHeckeRootFactor n χ
  let F₀ := flatBorelFamily p f
  let Γ := kpPartialArchimedeanGammaProduct R S
  let d := realCompletionCharacterData v.property ((χ (t.symm i) (t.symm j)).infiniteComponent v.val)
  let δ (ν : H) := d.exponent / (n : ℂ) + (ν (t.symm i) - ν (t.symm j))
  have hroot := root_lt_of_adjacent_step hij t hlen
  have hχroot := hχ _ _ hroot
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : V q, (Q q) b₁ = (permutation r ℝ τ)⁻¹ := by
    exact P₀.coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D)
      ((permutation r ℝ τ)⁻¹)
  refine ⟨b₁, hb₁, ?_⟩
  intro hprev X _ _ Kx qx g B η hg hB hη hη₀
  let b₂ : V q := b q * b₁⁻¹
  let w' := Function.update w q t
  let b' := Function.update b q b₂
  have hb' := shorter_projection D S w b hb hq t τ hw b₁ hb₁
  have hwq' : w' q = t := Function.update_self _ _ _
  have hbq' : b' q = b₂ := Function.update_self _ _ _
  have hb₂ : (Q q) b₂ = (permutation r ℝ t)⁻¹ := by
    have h := hb' q hq
    change (Q q) (b' q) = (permutation r ℝ (w' q))⁻¹ at h
    rwa [hwq', hbq'] at h
  have hbq : b q = b₂ * b₁ := (inv_mul_cancel_right _ _).symm
  have hwe : ∀ z ∈ S.erase q, w' z = w z := fun _ hz => Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
  have hbe : ∀ z ∈ S.erase q, b' z = b z := fun _ hz => Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
  obtain ⟨Kθ, ψ, hψ, hψ₀, hψ₁⟩ := exists_compact_cutoff (Icc 0 Real.pi) isCompact_Icc
  have hp := kpNumberFieldAdelicProjection_isCoveringMap D hOpen hπ
  obtain ⟨k, T, hk, hkq, hTD, hTV⟩ :=
    kpRealPartialIntertwiningJetStep (X := X) D c v.property _ U hζ hp hA S hq w w' b b'
      t hij hlen b₁ b₂ hb₁ hb₂ hw hbq hwq' hbq' hwe hbe ξ hχroot Kθ Kx qx
  let e : V q := (show V q from k (Real.pi / 2))⁻¹ * b₁
  let B' (z : ℝ × X) := (k z.1 : E) * ((e : E) * B z.2)
  let η' (z : ℝ × X) := ψ z.1 * η z.2
  have hkB : IsKPArchimedeanJetChart D (fun θ : ℝ => (k θ : E)) := by
    apply isKPArchimedeanJetChart_placeLift D q k hk
    simp only [show ∀ θ, (Q q) (k θ) = blockRotation r i θ from hkq]
    exact contMDiff_blockRotation r i
  have he : Pure (e : E) := by
    rw [← (P q).inclusion_coveredFactorProjection p e, ArchimedeanPlaceModel.finite_inclusion]
  have heB : IsKPArchimedeanJetChart D (fun _ : ℝ × X => (e : E)) := IsKPArchimedeanJetChart.const D he
  have hB' : IsKPArchimedeanJetChart D B' :=
    (hkB.comp D contDiff_fst).mul D (heB.mul D (hB.comp D contDiff_snd))
  have hη' : ContDiff ℝ ∞ η' := (hψ.comp contDiff_fst).mul (hη.comp contDiff_snd)
  have hη'₀ (z : ℝ × X) (hz : z ∉ Kθ ×ˢ Kx) : η' z = 0 := by
    by_cases h : z.1 ∈ Kθ
    · simp [η', hη₀ z.2 (fun hx => hz ⟨h, hx⟩)]
    · simp [η', hψ₀ z.1 h]
  obtain ⟨J, hJD, hJV⟩ := hprev (ℝ × X) (Kθ ×ˢ Kx) (2 + qx) g B' η' hg hB' hη' hη'₀
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hδr (ν : H) : (δ ν).re = (l (t.symm i) + (ν (t.symm i)).re) - (l (t.symm j) + (ν (t.symm j)).re) := by
    dsimp only [δ]
    rw [Complex.add_re, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.sub_re]
    rw [show d.exponent.re = (n : ℝ) * (l (t.symm i) - l (t.symm j)) from
      kpRealRootExponent_re v.property _ D c hl hroot.ne hχroot, mul_div_cancel_left₀ _ hn]
    ring
  have hδD : Differentiable ℂ δ :=
    (differentiable_const _).add ((differentiable_apply _).sub (differentiable_apply _))
  refine ⟨fun ν => T (δ ν) (J ν), (hTD.comp hδD.differentiableOn (parameter_mapsTo_strip hroot hδr)).clm_apply hJD, ?_⟩
  intro ν hν y
  have hz : 0 < (δ ν).re := by rw [hδr]; exact sub_pos.mpr (strict_dominance_of_convergence hν hroot)
  let g' (x : X) := B x * g
  have hg' (x : X) : Pure (g' x) := by
    dsimp only [g']; rw [map_mul, map_mul, hB.2.2 x, hg, mul_one]
  have hfν := flatBorelFamily_mem_kpPowerCenterInducedFunctions D c hOpen hπ hA σ hσ hf ν
  have hind := hfν.2.2.2
  have hlocal := kpRealCoveredIntertwiningConvergence D c v.property U hp.isLocalHomeomorph hA _
    (fun a => l a + (ν a).re) (hl.twist D c ν) (fun _ _ hij' => strict_dominance_of_convergence hν hij')
    (F₀ ν) hfν.1 hind
  have hInt := integrable_flatPartialArchimedeanKernel D hA hOpen hπ c σ hσ hξ hl hf hν S
  have hJ (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (x : X) :
      compactTestJetEval (Kθ ×ˢ Kx) (2 + qx) (θ, x) (J ν) =
        (Γ w' ν * η x) * Intg S w' b' (F₀ ν) ((↑(k θ * e) : E) * g' x) := by
    rw [hJV ν hν (θ, x)]
    simp only [η', hψ₁ θ hθ, one_mul, B', Subgroup.coe_mul, g', mul_assoc]
    rfl
  have hVal := hTV ν (F₀ ν) hind hlocal.1 hlocal.2 (hInt w b hb) (hInt w' b' hb') hz
    g' (fun x => Γ w' ν * η x) (J ν) hg' hJ y
  have hγ : gammaReal.denominator ((n : ℂ) * δ ν + (d.parity.val : ℂ)) = R q (t.symm i) (t.symm j) ν := by
    change _ = d.lFactor.denominator _
    unfold RealCharacterData.lFactor realTateL
    rw [ReciprocalEntire.denominator_shift]
    congr 1
    dsimp only [δ]
    rw [mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)]
    ring
  change compactTestJetEval Kx qx y (T (δ ν) (J ν)) = Γ w ν * (η y * Intg S w b (F₀ ν) (g' y))
  change compactTestJetEval Kx qx y (T (δ ν) (J ν)) =
    gammaReal.denominator ((n : ℂ) * δ ν + (d.parity.val : ℂ)) * ((Γ w' ν * η y) * Intg S w b (F₀ ν) (g' y)) at hVal
  rw [hVal, hγ]
  have hprod := kpPartialArchimedeanGammaProduct_update R S w hq hij t hw hlen ν
  change Γ w ν = R q (t.symm i) (t.symm j) ν * Γ w' ν at hprod
  rw [hprod]
  ring

private theorem contMDiff_complexAngleBlock {i j : Fin r} (hij : j.val = i.val + 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (matrixModel ℂ r) ∞ (kpComplexIntertwiningAngleBlock hij) := by
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hval : ContMDiff (matrixModel ℂ 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (Units.val : GeneralLinear 2 ℂ → _) := Units.contMDiff_val
  have h := (hval.comp kpComplexDiskAngleChart.1).contDiff
  exact ((ComplexBlock.contDiff_blockMat i.val (by omega)).comp h).contMDiff

include σ hσ in
private theorem complex_partial_induction_step
    {ε : A →* ℂˣ} {ξ : M →* ℂˣ} {l : Fin r → ℝ} {f : E → ℂ}
    (hξ : IsKPEisensteinCharacter D c σ ε ξ) (hl : IsKPEisensteinExponent D c ξ l)
    (hf : f ∈ borelInducedFunctions p U M mB ξ)
    (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ξ i j (χ i j))
    (S : Finset I) (w : I → W) (b : ∀ q : I, V q)
    (hb : ∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹)
    (v : VC) (hq : qC v ∈ S) {i j : Fin r} (hij : j.val = i.val + 1) (t : W)
    (hw : w (qC v) = Equiv.swap i j * t)
    (hlen : permutationInversionCount r (Equiv.swap i j * t) =
      permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r t)
    (s : GeneralLinear r ℂ →* E) (hs : ∀ a, p (s a) = (P (qC v)).inclusion r a) (hsc : Continuous s) :
    ∃ b₁ : V (qC v), (Q (qC v)) b₁ = (permutation r ℂ (Equiv.swap i j))⁻¹ ∧
      (HasKPPartialArchimedeanJetContinuation D hA l (kpArchimedeanHeckeRootFactor n χ) f S
        (Function.update w (qC v) t) (Function.update b (qC v) (b (qC v) * b₁⁻¹)) →
       HasKPPartialArchimedeanJetContinuation D hA l (kpArchimedeanHeckeRootFactor n χ) f S w b) := by
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  let q := qC v
  let τ := Equiv.swap i j
  let R := kpArchimedeanHeckeRootFactor n χ
  let F₀ := flatBorelFamily p f
  let Γ := kpPartialArchimedeanGammaProduct R S
  let b₁ : V q := kpComplexPlaceCoveredLift D v.property s hs ((permutation r ℂ τ)⁻¹)
  have hb₁ : (Q q) b₁ = (permutation r ℂ τ)⁻¹ := projection_kpComplexPlaceCoveredLift D v.property s hs _
  refine ⟨b₁, hb₁, ?_⟩
  intro hprev X _ _ Kx qx g B η hg hB hη hη₀
  have hp := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  have hfν (ν : H) := flatBorelFamily_mem_kpPowerCenterInducedFunctions D c hOpen hπ hA σ hσ hf ν
  have hind (ν : H) := (hfν ν).2.2.2
  obtain ⟨k, e, hdiag, hPart⟩ := kpComplexPartialPlaceRestriction D c v.property U ξ hA hξ.1 s hs hsc
  let z (ν : H) := ν + e
  let k' := k ∘ t.symm
  let δ (ν : H) := z ν (t.symm i) - z ν (t.symm j)
  let b₂ : V q := b q * b₁⁻¹
  let w' := Function.update w q t
  let b' := Function.update b q b₂
  have hb' := shorter_projection D S w b hb hq t τ hw b₁ hb₁
  have hwq' : w' q = t := Function.update_self _ _ _
  have hbq' : b' q = b₂ := Function.update_self _ _ _
  have hb₂ : (Q q) b₂ = (permutation r ℂ t)⁻¹ := by
    have h := hb' q hq
    change (Q q) (b' q) = (permutation r ℂ (w' q))⁻¹ at h
    rwa [hwq', hbq'] at h
  have hbq : b q = b₂ * b₁ := (inv_mul_cancel_right _ _).symm
  have hwe : ∀ a ∈ S.erase q, w' a = w a := fun _ ha => Function.update_of_ne (Finset.ne_of_mem_erase ha) _ _
  have hbe : ∀ a ∈ S.erase q, b' a = b a := fun _ ha => Function.update_of_ne (Finset.ne_of_mem_erase ha) _ _
  have hweights {a b : Fin r} (hab : a < b) :=
    kpComplexPlaceRootWeights D c v.property hA s hs ξ k e hdiag a b (χ a b) (hχ a b hab)
  have hgap (ν : H) {a b : Fin r} (hab : a < b) :
      (z ν a - z ν b).re = (l a + (ν a).re) - (l b + (ν b).re) := by
    obtain ⟨d, hd, _, he⟩ := hweights hab
    have h := kpComplexRootExponent_re D c v.property hl hab.ne (hχ a b hab) hd
    rw [he, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
    have h₀ := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0) h
    simp only [z, Pi.add_apply, Complex.sub_re, Complex.add_re] at h₀ ⊢
    linarith
  have hroot := root_lt_of_adjacent_step hij t hlen
  have hδr (ν : H) : (δ ν).re = (l (t.symm i) + (ν (t.symm i)).re) - (l (t.symm j) + (ν (t.symm j)).re) :=
    hgap ν hroot
  have hzD : Differentiable ℂ z := differentiable_id.add_const _
  have hδD : Differentiable ℂ δ :=
    ((differentiable_apply _).comp hzD).sub ((differentiable_apply _).comp hzD)
  obtain ⟨Ka, ψ, hψ, hψ₀, hψ₁⟩ := exists_compact_cutoff
    (Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi) (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨T, hTD, hTV⟩ :=
    kpComplexPartialIntertwiningJetStep (X := X) D v.property s hs hA S hq w w' b b' t hij hlen
      b₂ hb₂ hw hbq hwq' hbq' hwe hbe k Ka Kx qx
  let alg := kpComplexIntertwiningAngleBlock hij
  let phase := kpComplexIntertwiningAnglePhase k' i j
  let aLift (a : ℝ × ℝ) : V q := kpComplexPlaceCoveredLift D v.property s hs (alg a)
  let B' (y : (ℝ × ℝ) × X) := s (alg y.1) * B y.2
  let η' (y : (ℝ × ℝ) × X) := (ψ y.1 * phase y.1) * η y.2
  have hAlg := contMDiff_complexAngleBlock hij
  have hLiftC : Continuous aLift := (hsc.comp hAlg.continuous).subtype_mk _
  have hLiftB : IsKPArchimedeanJetChart D (fun a => (aLift a : E)) := by
    apply isKPArchimedeanJetChart_placeLift D q aLift hLiftC
    have hproj (a : ℝ × ℝ) : (Q q) (aLift a) = alg a :=
      projection_kpComplexPlaceCoveredLift D v.property s hs (alg a)
    simp only [hproj]
    exact hAlg
  have hB' : IsKPArchimedeanJetChart D B' :=
    (hLiftB.comp D contDiff_fst).mul D (hB.comp D contDiff_snd)
  have hphase : ContDiff ℝ ∞ phase := by
    unfold phase kpComplexIntertwiningAnglePhase polarPhase
    exact contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
  have hη' : ContDiff ℝ ∞ η' := ((hψ.mul hphase).comp contDiff_fst).mul (hη.comp contDiff_snd)
  have hη'₀ (y : (ℝ × ℝ) × X) (hy : y ∉ Ka ×ˢ Kx) : η' y = 0 := by
    by_cases h : y.1 ∈ Ka
    · simp [η', hη₀ y.2 (fun hx => hy ⟨h, hx⟩)]
    · simp [η', hψ₀ y.1 h]
  obtain ⟨J, hJD, hJV⟩ := hprev ((ℝ × ℝ) × X) (Ka ×ˢ Kx) (3 + qx) g B' η' hg hB' hη' hη'₀
  refine ⟨fun ν => T (δ ν) (J ν), (hTD.comp hδD.differentiableOn (parameter_mapsTo_strip hroot hδr)).clm_apply hJD, ?_⟩
  intro ν hν x
  have hregion : z ν ∈ kpComplexIntertwiningRegion t := by
    intro a b hab _
    rw [hgap ν hab]
    exact sub_pos.mpr (strict_dominance_of_convergence hν hab)
  have hz : 0 < (δ ν).re := by rw [hδr]; exact sub_pos.mpr (strict_dominance_of_convergence hν hroot)
  let g' (y : X) := B y * g
  have hg' (y : X) : Pure (g' y) := by
    dsimp only [g']; rw [map_mul, map_mul, hB.2.2 y, hg, mul_one]
  have hInt := integrable_flatPartialArchimedeanKernel D hA hOpen hπ c σ hσ hξ hl hf hν S
  let S₀ := S.erase q
  let lν (a : Fin r) := l a + (ν a).re
  have hW := kpPartialArchimedeanWeightIntegrable D hA lν
    (fun _ _ hab => strict_dominance_of_convergence hν hab) S₀ w' b'
    (fun a ha => hb' a (Finset.mem_of_mem_erase ha)) (1 : E) (by rw [map_one, map_one])
  have hWt : Integrable (fun y => iwasawaWeight K r (fun a => lν a + borelRho r a) (p (Arg S₀ w' b' y)))
      (MF S₀ w') := by simpa only [mul_one] using hW
  have hSm : IsArchimedeanSmooth p (Intg S₀ w' b' (F₀ ν)) :=
    kpArchimedeanPartialIntegralSmoothness D hA hOpen hπ c σ hσ ε _ lν
      (hξ.twist D c hOpen hπ hσ ν) (hl.twist D c ν) (F₀ ν) (hfν ν)
      (KPPartialArchimedeanInversionCoordinates S₀ w') (MF S₀ w') (Arg S₀ w' b')
      (continuous_kpPartialArchimedeanInversionArgument D hA hp S₀ w' b')
      (finite_projection_kpPartialArchimedeanInversionArgument D hA S₀ w' b') hWt
  have hPS (a : E) := hPart f hf.2.1 hind ν S₀ (Finset.notMem_erase _ _) w' b' a hSm
  have hJ (a : ℝ × ℝ) (ha : a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi) (y : X) :
      compactTestJetEval (Ka ×ˢ Kx) (3 + qx) (a, y) (J ν) =
        phase a * ((Γ w' ν * η y) * Intg S w' b' (F₀ ν) (s (alg a) * g' y)) := by
    rw [hJV ν hν (a, y)]
    simp only [η', hψ₁ a ha, one_mul, B', g', mul_assoc]
    change Γ w' ν * (phase a * (η y * Intg S w' b' (F₀ ν) (s (alg a) * (B y * g)))) =
      phase a * (Γ w' ν * (η y * Intg S w' b' (F₀ ν) (s (alg a) * (B y * g))))
    rw [mul_left_comm]
  have hVal := hTV (z ν) (F₀ ν) hregion hz (hInt w b hb) (hInt w' b' hb') hPS
    g' (fun y => Γ w' ν * η y) (J ν) hg' hJ x
  have hγ : gammaComplex.denominator (complexSimpleGammaArgument n (k' j - k' i) (δ ν)) =
      R q (t.symm i) (t.symm j) ν := by
    obtain ⟨d, hd, hk, he⟩ := hweights hroot
    have hr := kpArchimedeanHeckeRootFactor_complex_eq n χ v (t.symm i) (t.symm j) d hd ν
    change R q (t.symm i) (t.symm j) ν = _ at hr
    rw [hr]
    simp only [ComplexCharacterData.lFactor, complexTateL, ReciprocalEntire.denominator_shift]
    congr 1
    simp only [k', Function.comp_apply]
    rw [complexSimpleGammaArgument, hk, he, Int.natAbs_mul,
      Int.natAbs_natCast, ← neg_sub (k (t.symm i)) (k (t.symm j)), Int.natAbs_neg]
    push_cast
    simp only [δ, z, Pi.add_apply]
    ring
  change compactTestJetEval Kx qx x (T (δ ν) (J ν)) = Γ w ν * (η x * Intg S w b (F₀ ν) (g' x))
  change compactTestJetEval Kx qx x (T (δ ν) (J ν)) =
    gammaComplex.denominator (complexSimpleGammaArgument n (k' j - k' i) (δ ν)) *
      ((Γ w' ν * η x) * Intg S w b (F₀ ν) (g' x)) at hVal
  rw [hVal, hγ]
  have hprod := kpPartialArchimedeanGammaProduct_update R S w hq hij t hw hlen ν
  change Γ w ν = R q (t.symm i) (t.symm j) ν * Γ w' ν at hprod
  rw [hprod]
  ring

/-- Every partial archimedean inversion integral of an induced flat section has
normalized chart jets on the common strip. -/
def KPPartialArchimedeanJetNormalizationStatement : Prop :=
  have := ‹∀ q, IsTopologicalGroup (D.localCocycle q).Extension›
  (primitiveRoots n K).Nonempty →
  (∀ v : VC, ∃ s : GeneralLinear r ℂ →* E, Continuous s ∧ ∀ a, p (s a) = (P (qC v)).inclusion r a) →
  ∀ (ε : A →* ℂˣ) (ξ : M →* ℂˣ) (l : Fin r → ℝ) (χ : Fin r → Fin r → HeckeCharacter K),
    IsKPEisensteinCharacter D c σ ε ξ → IsKPEisensteinExponent D c ξ l →
    (∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ξ i j (χ i j)) →
    ∀ f ∈ borelInducedFunctions p U M mB ξ,
      ∀ (S : Finset I) (w : I → W) (b : ∀ q : I, V q),
        (∀ q ∈ S, (Q q) (b q) = (permutation r (Scal q) (w q))⁻¹) →
        HasKPPartialArchimedeanJetContinuation D hA l (kpArchimedeanHeckeRootFactor n χ) f S w b

include σ hσ in
theorem kpPartialArchimedeanJetNormalization : KPPartialArchimedeanJetNormalizationStatement D hA hOpen hπ c σ hσ := by
  intro hζ hs ε ξ l χ hξ hl hχ f hf S
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  apply kpPartialArchimedeanJetInduction D hA l (kpArchimedeanHeckeRootFactor n χ) f hf.2.1 S
  intro w b hb q hq i j hij t hw hlen
  cases q with
  | inl v =>
    exact real_partial_induction_step D hA hOpen hπ c σ hσ hζ hξ hl hf χ hχ S w b hb v hq hij t hw hlen
  | inr v =>
    obtain ⟨s, hsc, hs₀⟩ := hs v
    exact complex_partial_induction_step D hA hOpen hπ c σ hσ hξ hl hf χ hχ S w b hb v hq hij t hw hlen s hs₀ hsc

end Langlands.KazhdanPatterson
