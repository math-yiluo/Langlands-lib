import Langlands.Representation.RealReductive.Bridge.HarrisBasicLineFamily
import Langlands.Representation.RealReductive.Bridge.HarrisParabolicLine
import Langlands.Representation.RealReductive.BasicCentralCharacterStatement

/-! # A basic representation of the Harris similitude group as tempered constituents or as a
point of a basic trace family

Let `π_{δ,ν}` be a basic representation of the Harris similitude group with central character
`χ⁻¹`. The vectors of the split part orthogonal to the central split Lie algebra form either
the zero space or a line. In the first case (or when the space of `π_{δ,ν}` is zero),
`π_{δ,ν}` is the orthogonal sum of finitely many tempered Harris representations with central
character `χ⁻¹`, and its trace is the sum of their traces. In the second case `ν` lies on a line
`ν₀ + s α` with `α` vanishing on the central split Lie algebra, and the traces of
`π_{δ, ν₀ + s α}` form a one-dimensional basic trace family (Clozel–Delorme 1990, §5.2 and
Théorème 1). -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean (linearRepresentation)
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal SimilitudeAmbient

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C

/-- **Expansion of one basic representation.** A basic representation `π_{δ,ν}` of the Harris
similitude group with central character `χ⁻¹` is either the orthogonal sum of the images of
finitely many intertwining isometric embeddings of tempered Harris representations with central
character `χ⁻¹`, with trace the sum of their traces, or the member at a point `s` of a
one-dimensional basic trace family along a line `ν₀ + s α`, with `α` vanishing on the central
split Lie algebra, whose constituents at `t` are realized by intertwining isometric embeddings
with orthogonal images spanning `π_{δ, ν₀ + (t i) α}`. -/
theorem exists_basicTermExpansion (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    [IsHaarMeasure μ]
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} R)
    (hS52 : InductionBasicStatement.{w, w, h})
    (hS84 : letI : Module.Finite ℚ A := D.finite_rat
      BasicCentralCharacterStatement.{w, w, h} R)
    (hS91 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      InducedTraceHolomorphyStatement.{w, w, h} R) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{w, h} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), P.IsBasicData δ ν →
      RealReductive.HasCentralCharacter R
        (linearRepresentation (P.normalizedInduction δ ν).action) χ⁻¹ →
      (∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C)
        (e : ∀ k, (Q k).Space →ₗᵢ[ℂ] (P.normalizedInduction δ ν).Space),
        (∀ k, (Q k).IsTempered μ) ∧
        (∀ k, KottwitzReal.HasCentralCharacter σ (Q k).linearAction χ⁻¹) ∧
        (∀ k, ∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : (Q k).Space),
          (Q k).action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) ∧
        (∀ k (g : G) x, e k ((Q k).action g x) = (P.normalizedInduction δ ν).action g (e k x)) ∧
        (∀ k k', k ≠ k' → ∀ x y, ⟪e k x, e k' y⟫_ℂ = 0) ∧
        (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤ ∧
        ∀ (f : KottwitzReal.TestFunction σ χ) (c : Fin m → ℂ),
          (∀ k, (Q k).HasTrace μ f.toFun (c k)) →
          HasTraceOn (P.normalizedInduction δ ν).action (R).zeroGroup
            (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)
            f.toFun (∑ k, c k)) ∨
      (∃ (B : BasicTraceFamily.{u,v,w,h} D C χ μ) (ν₀ α : P.ComplexDual) (s : Fin B.dim → ℂ),
        B.dim = 1 ∧ ν = ν₀ + (∑ i, s i) • α ∧ α ≠ 0 ∧ (∀ X, α (P.centralSplitInclusion X) = 0) ∧
        (∀ (f : KottwitzReal.TestFunction σ χ) (s' : Fin B.dim → ℂ),
          HasTraceOn (P.normalizedInduction δ (ν₀ + (∑ i, s' i) • α)).action (R).zeroGroup
            (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)
            f.toFun (B.trace f s')) ∧
        (∀ t : Fin B.dim → ℝ,
          ∃ e : ∀ k, (B.constituent t k).Space →ₗᵢ[ℂ]
              (P.normalizedInduction δ (ν₀ + (((∑ i, t i : ℝ) : ℂ) * Complex.I) • α)).Space,
            (∀ k (g : G) x, e k ((B.constituent t k).action g x) =
              (P.normalizedInduction δ (ν₀ + (((∑ i, t i : ℝ) : ℂ) * Complex.I) • α)).action g
                (e k x)) ∧
            (∀ k k', k ≠ k' → ∀ x y, ⟪e k x, e k' y⟫_ℂ = 0) ∧
            (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) ∧
        ∀ t : Fin B.dim → ℝ,
          HarrisCompactFamilyEquivalent D C (B.constituent t) (B.constituent 0)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  have : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  intro P δ ν hδ hcent
  let φ : G₁ ≃ₜ* (R).zeroGroup := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  have hφμ : (Measure.map φ μ).IsHaarMeasure := φ.isHaarMeasure_map μ
  have hR : (R).IsInnerType :=
    connectedRealPointsInnerType _ _ _ (harrisSimilitudeConnectedRealPoints D C)
  rcases subsingleton_or_nontrivial (P.normalizedInduction δ ν).Space with hsub | hnt
  · left
    refine ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, Subsingleton.elim _ _,
      fun f c _ => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact hasTraceOn_zero_of_subsingleton _ _ _ _
  have hrank := harrisSimilitude_finrank_splitPart_le D C P
  rcases P.orthogonal_eq_zero_or_line hrank with hzero | ⟨u, H₁, hu, hH₁, -, hline⟩
  · left
    refine exists_temperedConstituents.{u,v,w,h} D C χ μ hS83 hS52 P δ ν hδ
      (fun H hH => ?_) hcent
    rw [hzero H hH, map_zero, Complex.zero_re]
  right
  let α : P.ComplexDual := ParabolicPair.ComplexDual.ofReal (P := P) u
  obtain ⟨hdec, -, -, -, hre⟩ := P.line_apply_of_orthogonal u H₁ hu hH₁ hline ν
  have hα : ∀ X, α (P.centralSplitInclusion X) = 0 := fun X => by
    change ((u (P.centralSplitInclusion X) : ℝ) : ℂ) = 0
    rw [hu X, Complex.ofReal_zero]
  have hα0 : α ≠ 0 := by
    intro h0
    have h1 : α H₁ = 0 := by rw [h0]; rfl
    change ((u H₁ : ℝ) : ℂ) = 0 at h1
    rw [hH₁, Complex.ofReal_one] at h1
    exact one_ne_zero h1
  have hcentLine : ∀ s : ℂ, RealReductive.HasCentralCharacter R
      (linearRepresentation (P.normalizedInduction δ (ν - ν H₁ • α + s • α)).action) χ⁻¹ :=
    fun s => by
      have heq : ν - ν H₁ • α + s • α = ν + (s - ν H₁) • α := by
        rw [sub_smul]
        abel
      rw [heq]
      exact P.hasCentralCharacter_add hR hS84 hδ χ⁻¹ hcent _ fun X => by
        show (s - ν H₁) * α (P.centralSplitInclusion X) = 0
        rw [hα X, mul_zero]
  have hcent₀ : RealReductive.HasCentralCharacter R
      (linearRepresentation (P.normalizedInduction δ (ν - ν H₁ • α)).action) χ⁻¹ := by
    have h0 := hcentLine 0
    rwa [zero_smul, add_zero] at h0
  have hnt₀ : Nontrivial (P.normalizedInduction δ (ν - ν H₁ • α)).Space := by
    rcases subsingleton_or_nontrivial (P.normalizedInduction δ (ν - ν H₁ • α)).Space with
      h0 | h0
    · have := P.subsingleton_normalizedInduction δ (ν - ν H₁ • α) ν
      exact absurd this (not_subsingleton _)
    · exact h0
  have hcontχ : Continuous (splitCharacterOfCenter D C χ) := by
    have hc : ∀ (a : (R).splitComponent) (x : (P.normalizedInduction δ (ν - ν H₁ • α)).Space),
        (P.normalizedInduction δ (ν - ν H₁ • α)).action a x =
          ((splitCharacterOfCenter D C χ)⁻¹ a : ℂ) • x :=
      fun a x => hcent₀ ⟨a.val, harrisSimilitude_splitComponent_le_center D C a.2⟩ x
    have h1 := continuous_of_action_eq_smul
      (P.normalizedInduction δ (ν - ν H₁ • α)).continuous_action _ _ hc
    have h2 : Continuous fun a => ((splitCharacterOfCenter D C χ)⁻¹ a)⁻¹ := h1.inv
    have h3 : (fun a => ((splitCharacterOfCenter D C χ)⁻¹ a)⁻¹) =
        splitCharacterOfCenter D C χ := by
      funext a
      rw [MonoidHom.inv_apply, inv_inv]
    rwa [h3] at h2
  have hcov := fun H => ParabolicPair.exp_centralSplit_eq hR hS84
    (harrisSimilitude_splitComponent_le_center D C) P (ν := ν - ν H₁ • α)
    (hδ : P.IsBasicData δ (ν - ν H₁ • α)) χ⁻¹ hcent₀ (splitCharacterOfCenter D C χ)
    (fun _ _ => rfl) H
  have htr : ∀ f : KottwitzReal.TestFunction σ χ, ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ s : ℂ,
      HasTraceOn (P.normalizedInduction δ (ν - ν H₁ • α + s • α)).action (R).zeroGroup
        (Measure.map φ μ) f.toFun (T s) := fun f =>
    P.exists_lineTrace hR hS91 (ν₀ := ν - ν H₁ • α) hδ
      (splitCharacterOfCenter D C χ) hcontχ hcov α hα (Measure.map φ μ) hφμ
      (harrisSimilitudeTestFunction D C f)
  obtain ⟨B, hdim, hBtr, hBcon, hBcpt⟩ := exists_basicTraceFamily_of_line.{u,v,w,h} D C χ μ hS83 hS52
    P δ (ν - ν H₁ • α) α hδ hre (fun t => hcentLine _) htr
  refine ⟨B, ν - ν H₁ • α, α, fun _ => ν H₁, hdim, ?_, hα0, hα, hBtr, hBcon, hBcpt⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, one_smul]
  exact hdec

end Langlands.RealReductive.Bridge
