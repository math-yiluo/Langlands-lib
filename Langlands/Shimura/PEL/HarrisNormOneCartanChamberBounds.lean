import Langlands.Analysis.HeadCoordinateExpansion
import Langlands.Shimura.PEL.HarrisNormOneDiagonalCartanExpansion
import Langlands.Shimura.PEL.HarrisNormOneTestExponents
import Langlands.Shimura.PEL.HarrisNormOneTranslatedCharacterDecay

/-! # Tempered character estimates on individual Cartan chambers -/

noncomputable section

open NumberField Algebra MeasureTheory Matrix Set
open Langlands.Analysis
open scoped Classical Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => E →+* ℝ
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "ρ" => normOneMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

/-- In a regular elliptic chamber the weighted character is bounded on compact
parameter ranges. -/
def HarrisNormOneEllipticChamberBoundStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure (normOne D.rationalInvolution)),
    μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsTempered μ → HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (m : ℕ) (X : (Fin m → ℝ) →ₗ[ℝ] 𝔧) (b : G₁) (s : Mˣ)
      (z : (Fin m → ℝ) → I → Fin n → ℂ),
      (∀ x y, Commute (X x : M) (X y : M)) → (∀ x, Commute (ρ b) (X x : M)) →
      let τ (x : Fin m → ℝ) := b * exp₁ (X x)
      (∀ x, δ s (τ x) = fun v => diagonal (z x v)) →
      ∀ U K : Set (Fin m → ℝ), IsOpen U → IsPreconnected U → U.Nonempty → IsCompact K →
        (∀ x ∈ U, IsRegularSemisimple D C (τ x).val) →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ U ∩ K,
          Real.sqrt (harrisAbsoluteWeylDiscriminant D C (τ x).val) * ‖Θ (τ x).val‖ ≤ B

theorem harrisNormOneEllipticChamberBound :
    HarrisNormOneEllipticChamberBoundStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hP hχ hΘ m X b s z hX hb τ hz U K ho hc hne hK hreg
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨N, r, h⟩ := harrisNormOneDiagonalCartanExpansion D C χ μ hμ P Θ hP hχ hΘ
    m X b s z hX hb hz x₀ (hreg x₀ hx₀)
  obtain ⟨d, hd⟩ := h U ho hc hreg
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_coordinateExponentialPolynomial N r d).continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x hx => ?_⟩
  rw [← norm_diagonal_profile D C Θ (τ x) s (z x) (hz x)]
  exact ((congrArg norm (hd hx.1)).le.trans (hB x hx.2)).trans (le_max_left _ _)

variable {r : ℕ} (D' : CentralSimpleUnitaryData E F A (r + 2))
  (C' : HarrisSignatureCharts D'.toSecondKindInvolution (r + 2) Φ)
  {J : Type} [Fintype J] [DecidableEq J] (re : (E →+* ℝ) ≃ J)

local notation "a" => fun t => (harrisNormOneBoost D' C' re t).val

/-- On a product of the positive split ray with a regular phase chamber,
the discriminant-weighted tempered character is polynomially bounded in the
split parameter over compact phase ranges. -/
def HarrisNormOneSplitChamberBoundStatement : Prop :=
  ∀ (χ : Subgroup.center (AlgebraInvolution.Points D'.rationalInvolution ℝ) →* ℂˣ)
    (μ : Measure (normOne D'.rationalInvolution)), μ.IsHaarMeasure →
    ∀ (P : RealRepresentation.{u,v,w,h} D' C')
      (Θ : AlgebraInvolution.Points D'.rationalInvolution ℝ → ℂ),
    P.IsTempered μ → HasCentralCharacter D'.rationalInvolution P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    ∀ (m : ℕ) (X : (Fin (m + 1) → ℝ) →ₗ[ℝ] normOneMatrixLie D' C')
      (b : normOne D'.rationalInvolution) (s : (I → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ)ˣ)
      (z : I → Fin (r + 2) → (Fin m → ℝ) → ℂ),
      (m + 1 = Fintype.card I * (r + 2)) → Function.Injective X →
      (∀ x y, Commute (X x : I → Matrix (Fin (r + 2)) (Fin (r + 2)) ℂ) (X y)) →
      (∀ x, Commute (normOneMatrixRealization D' C' b) (X x)) →
      let τ (x : Fin (m + 1) → ℝ) := b * harrisNormOneMatrixExponential D' C' (X x)
      let k := rankOneVandermondeWeights r C'.distinguished
      (∀ t x, a t * τ x = τ (Fin.cons (t + x 0) (Fin.tail x))) →
      (∀ t, normOneConjugatedMatrixRealization D' C' s (a t) =
        fun v => diagonal (fun i => (Real.exp (k v i * t) : ℂ))) →
      (∀ x, normOneConjugatedMatrixRealization D' C' s (τ (Fin.cons 0 x)) =
        fun v => diagonal (fun i => z v i x)) →
      (∀ v i, Continuous (z v i)) →
      ∀ U K : Set (Fin m → ℝ), IsOpen U → IsPreconnected U → U.Nonempty → IsCompact K →
        (∀ t : ℝ, 0 < t → ∀ x ∈ U, IsRegularSemisimple D' C' (τ (Fin.cons t x)).val) →
        ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ (t : ℝ), 0 < t → ∀ x ∈ U ∩ K,
          Real.sqrt (harrisAbsoluteWeylDiscriminant D' C' (τ (Fin.cons t x)).val) *
            ‖Θ (τ (Fin.cons t x)).val‖ ≤ B * (1 + t) ^ N

theorem harrisNormOneSplitChamberBound :
    HarrisNormOneSplitChamberBoundStatement.{u,v,w,h} D' C' re := by
  intro χ μ hμ P Θ hP hχ hΘ m X b s z hm hinj hX hb τ k hτ ha hphase hzc U K ho hc hne hK hreg
  obtain ⟨x₀, hx₀⟩ := hne
  let V : Set (Fin (m + 1) → ℝ) := {q | 0 < q 0 ∧ Fin.tail q ∈ U}
  have hoV : IsOpen V :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter
      (ho.preimage (continuous_pi fun i => continuous_apply i.succ))
  have hcV : IsPreconnected V := by
    let e (p : ℝ × (Fin m → ℝ)) : Fin (m + 1) → ℝ := Fin.cons p.1 p.2
    have he : Continuous e := by
      apply continuous_pi
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact continuous_fst
      · exact (continuous_apply j).comp continuous_snd
    have hV : V = e '' (Ioi 0 ×ˢ U) := by
      ext q
      constructor
      · intro hq
        exact ⟨(q 0, Fin.tail q), hq, Fin.cons_self_tail q⟩
      · rintro ⟨⟨t, x⟩, hx, rfl⟩
        exact hx
    rw [hV]
    exact (isPreconnected_Ioi.prod hc).image e he.continuousOn
  have hregV (q : Fin (m + 1) → ℝ) (hq : q ∈ V) : IsRegularSemisimple D' C' (τ q).val := by
    rw [← Fin.cons_self_tail q]
    exact hreg _ hq.1 _ hq.2
  let z' (q : Fin (m + 1) → ℝ) (v : I) (i : Fin (r + 2)) :=
    (Real.exp (k v i * q 0) : ℂ) * z v i (Fin.tail q)
  have hz' (q : Fin (m + 1) → ℝ) :
      normOneConjugatedMatrixRealization D' C' s (τ q) = fun v => diagonal (z' q v) := by
    have hq : a (q 0) * τ (Fin.cons 0 (Fin.tail q)) = τ q := by
      simpa only [Fin.cons_zero, Fin.tail_cons, add_zero, Fin.cons_self_tail] using
        hτ (q 0) (Fin.cons 0 (Fin.tail q))
    rw [← hq, map_mul, ha, hphase]
    funext v
    exact diagonal_mul_diagonal _ _
  obtain ⟨N, roots, hexp⟩ := harrisNormOneDiagonalCartanExpansion D' C' χ μ hμ P Θ hP hχ hΘ
    (m + 1) X b s z' hX hb hz' (Fin.cons 1 x₀) (hreg 1 zero_lt_one x₀ hx₀)
  obtain ⟨d, hd⟩ := hexp V hoV hcV hregV
  obtain ⟨α, deg, c, hinj', hc', hhead⟩ := headCoordinateExpansion N roots d
  let profile (t : ℝ) (x : Fin m → ℝ) :=
    (∏ v, (vandermonde (z' (Fin.cons t x) v)).det) * Θ (τ (Fin.cons t x)).val
  have hprofile (t : ℝ) (ht : 0 < t) (x : Fin m → ℝ) (hx : x ∈ U) :
      profile t x = ∑ i, c i x * (t : ℂ) ^ deg i * Complex.exp (α i * (t : ℂ)) :=
    (hd (x := Fin.cons t x) ⟨ht, hx⟩).trans (hhead t x)
  have hinv (g g' : normOne D'.rationalInvolution)
      (hg : IsRegularSemisimple D' C' g.val) (hconj : IsConj g g') : Θ g.val = Θ g'.val :=
    harrisRegularCharacterInvariance D' C' χ μ hμ P Θ hχ hΘ hg
      ((normOne D'.rationalInvolution).subtype.map_isConj hconj)
  have hcompare := harrisNormOneSplitLocalComparison D' C' m X b hm hinj hX hb a s k z hτ ha
    hphase hzc (fun g => Θ g.val) profile hinv (fun t x => rfl) U ho hreg
  have hβ : (vandermondeLeadingWeight k : ℝ) = (r : ℝ) + 1 := by
    simp only [k, vandermondeLeadingWeight_rankOne, Int.cast_add, Int.cast_natCast, Int.cast_one]
  rw [hβ] at hcompare
  have hzero := harrisNormOneTestExponents D' C' μ hμ (fun t x => Θ (a t * x).val)
    ((r : ℝ) + 1) (by positivity)
    (fun s hs hsr f => by
      obtain ⟨B, _, hB⟩ :=
        harrisNormOneTranslatedCharacterDecay D' C' re χ μ hμ P Θ hP hχ hΘ s hs hsr f
      exact ⟨B, hB⟩)
    U profile α deg c ho hinj' hc' hprofile hcompare
  obtain ⟨B, p, hB₀, hB⟩ := exponentialPolynomial_bound_of_nonpositive hK α deg c hc' hzero
  refine ⟨B, p, hB₀, fun t ht x hx => ?_⟩
  rw [← norm_diagonal_profile D' C' Θ _ s _ (hz' (Fin.cons t x))]
  change ‖profile t x‖ ≤ _
  rw [hprofile t ht x hx.1]
  exact hB t x ht.le hx.1 hx.2

end Langlands.Shimura.KottwitzReal
