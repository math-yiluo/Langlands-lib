import Langlands.Representation.NormalizedIntertwining.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.SegmentDiagramDescent

/-!
# Inputs for the generic segment diagram

The analytic argument in `SegmentDiagramDescent` requires a factorization of the
reversal and regularity and image information for the full operators. These
inputs give the conclusion of Mœglin–Waldspurger, §I.11, with the segment
parameters in the Library statement.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

set_option maxHeartbeats 1500000 in
/-- The operator and reversal data for a diagram over the parameter map `θ`. -/
def HasSegmentDiagramInputs
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (w' w σ : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ) (μ : (ι → ℂ) → Fin C.length → ℂ) (s : ι → ℂ) : Prop :=
  let T := F.canonicalTopologicalData
  let π₂ := permutedBlocks w' π
  let π₃ := permutedBlocks (w * w') π
  let π₅ := permutedBlocks (σ * w * w') π
  let lam := fun t => permutedParameter w' (θ t)
  let wlam := fun t => permutedParameter (w * w') (θ t)
  let σwlam := fun t => permutedParameter (σ * w * w') (θ t)
  let H₁ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν w' π) θ
  let H₂ : RationalFamily π₂ π₃ lam wlam → Prop :=
    IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (B := permutedShape B w') w π₂) lam
  let H₃ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (w * w') π) θ
  let H₄ : RationalFamily π₂ π₅ lam σwlam → Prop :=
    IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (B := permutedShape B w') (σ * w) π₂) lam
  let H₅ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (σ * w * w') π) θ
  let H₆ : RationalFamily π₃ π₅ wlam σwlam → Prop :=
    IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
      (B := permutedShape B (w * w')) σ π₃) wlam
  IsHolomorphicAt H₁ s ∧ IsHolomorphicAt H₂ s ∧ IsHolomorphicAt H₃ s ∧ IsHolomorphicAt H₅ s ∧
    (∃ A₄, IsValueAt H₄ s A₄ ∧ A₄ ≠ 0) ∧ (∃ R, H₆ R) ∧
    (∀ A₂ A₃, IsValueAt H₂ s A₂ → IsValueAt H₃ s A₃ → letI := T.topology
      A₂.range = A₃.range) ∧
    ∃ (D : ∀ t, InducedMap T (permutedShape B w') π₂ (lam t) J (μ t))
      (E : ∀ t, InducedMap T C J (μ t) π₃ (wlam t))
      (d : CompactChart T (permutedShape B w') π₂ →ₗ[ℂ] CompactChart T C J)
      (e : CompactChart T C J →ₗ[ℂ] CompactChart T (permutedShape B (w * w')) π₃),
      (∀ t, Function.Surjective (D t)) ∧ (∀ t, Function.Injective (E t)) ∧
      (∀ t f, compactRestriction (D t f) = d (compactRestriction f)) ∧
      (∀ t f, compactRestriction (E t f) = e (compactRestriction f)) ∧
      ∀ L, H₂ L → ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t)

set_option maxHeartbeats 1500000 in
/-- For the data in §I.11, the full operators and the reversal supply the
inputs to the analytic argument at the specified parameter. -/
def GenericSegmentDiagramInputsStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (m : ℕ) (n k : Fin m → ℕ)
    (π : letI := F.canonicalTopologicalData.topology
      ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier)),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Whittaker.IsGeneric ψ (n i) (π i).representation ∧ IsUnitarizable (π i).representation) →
    ∀ ε : ℝ, ε ≤ 1 →
    (∀ i, letI := F.canonicalTopologicalData.topology
      ∃ (C : BlockShape (n i + 1))
        (δ : ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (C.size l) F.Carrier))
        (v : Fin C.length → ℝ),
        (∀ l, Representation.IsIrreducible (δ l).representation ∧
          IsUnitarizable (δ l).representation ∧
          F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation) ∧
        (∀ l, |v l| < 1 / 2 ∧ ε ≤ 1 - 2 * |v l|) ∧
        Nonempty (π i ≅ F.canonicalTopologicalData.twistedProductInduced C δ v)) →
    ∀ (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k)),
    (∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => π i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation)) →
    ∀ (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ),
    let S := segmentShape n k
    let π' := permutedBlocks (B := S) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)
    let lam' := fun t => permutedParameter (B := S) w'⁻¹ (segmentParameter k t)
    (∀ j₁ j₂ : Fin (∑ i, (k i + 1)), j₁ < j₂ → -ε < (lam' s j₁ - lam' s j₂).re) →
    (∀ (i : Fin m) (c₁ c₂ : Fin (k i + 1)), c₁ < c₂ →
      σ (segmentPosition k ⟨i, c₁⟩) < σ (segmentPosition k ⟨i, c₂⟩)) →
    (∀ i j : Fin m, i < j → -ε < (s i - s j).re) →
    HasSegmentDiagramInputs ψ ν π' J w' (segmentReversal k) σ lam' (fun t => t) s

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 4500000 in
/-- Express the analytic assembly in the successive permutation coordinates of
the diagram. -/
theorem segmentDiagram_of_inputs (hC : NormalizedCocycleStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B C : BlockShape N} (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData C)
    (w' w σ : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ) (μ : (ι → ℂ) → Fin C.length → ℂ) (s : ι → ℂ) :
    let S₂ := permutedShape B w'
    let ρ := permutedBlocks (B := B) w' π
    let lam : (ι → ℂ) → Fin S₂.length → ℂ := fun t => permutedParameter (B := B) w' (θ t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (ι → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₁ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := B) w' π) θ
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := S₂) w ρ) lam
    let H₃ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := B) (w * w') π) θ
    let H₄ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := S₂) (σ * w) ρ) lam
    let H₅ := IsRestrictedPresentation
      (IsNormalizedPresentation F ψ ν (B := B) (σ * w * w') π) θ
    let H₆ := IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (B := S₃) σ wρ) wlam
    HasSegmentDiagramInputs (B := B) (C := C) ψ ν π J w' w σ θ μ s →
    ∃ E : ∀ t, InducedMap F.canonicalTopologicalData C J (μ t) (B' := S₃) wρ (wlam t),
      (∃ e : CompactChart F.canonicalTopologicalData C J →ₗ[ℂ]
          CompactChart F.canonicalTopologicalData S₃ wρ,
        ∀ t f, compactRestriction (E t f) = e (compactRestriction f)) ∧
      (∀ t, Function.Injective (E t)) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ →
        letI := F.canonicalTopologicalData.topology
        (E t).range = A₂.range) ∧
      let HN : RationalFamily (B := C) (B' := permutedShape S₃ σ) J
          (permutedBlocks (B := S₃) σ wρ) μ
          (fun t => permutedParameter (B := S₃) σ (wlam t)) → Prop :=
        fun Q => ∃ P₆, H₆ P₆ ∧ ∀ (t : ι → ℂ) (f : induced F.canonicalTopologicalData C J (μ t))
          (g : GeneralLinear N F.Carrier),
          P₆.denAt t • inducedEval (Q.num t f) g =
          Q.denAt t • inducedEval (P₆.num t (E t f)) g
      (∀ t : ι → ℂ, IsHolomorphicAt H₁ t → IsHolomorphicAt H₂ t → IsHolomorphicAt H₃ t →
        IsHolomorphicAt H₄ t → IsHolomorphicAt H₅ t → IsHolomorphicAt HN t →
        ∀ A₁ A₂ A₃ A₄ A₅ Aσ, IsValueAt H₁ t A₁ → IsValueAt H₂ t A₂ → IsValueAt H₃ t A₃ →
          IsValueAt H₄ t A₄ → IsValueAt H₅ t A₅ → IsValueAt HN t Aσ →
          (∀ f g, inducedEval (A₃ f) g = inducedEval (A₂ (A₁ f)) g) ∧
            (∀ f g, inducedEval (A₅ f) g = inducedEval (A₄ (A₁ f)) g) ∧
            ∀ f h, E t h = A₂ f → ∀ g, inducedEval (Aσ h) g = inducedEval (A₄ f) g) ∧
      IsHolomorphicAt H₁ s ∧ IsHolomorphicAt H₂ s ∧ IsHolomorphicAt H₃ s ∧
        IsHolomorphicAt H₄ s ∧ IsHolomorphicAt H₅ s ∧ IsHolomorphicAt HN s ∧
        ∀ A₃ Aσ, IsValueAt H₃ s A₃ → IsValueAt HN s Aσ →
          (∀ f, ∃ h, ∀ g, inducedEval (E s h) g = inducedEval (A₃ f) g) ∧
            (∀ h, ∃ f, ∀ g, inducedEval (E s h) g = inducedEval (A₃ f) g) ∧ Aσ ≠ 0 := by
  intro S₂ ρ lam S₃ wρ wlam H₁ H₂ H₃ H₄ H₅ H₆ hdata
  obtain ⟨h₁, h₂, h₃, h₅, h₄, h₆, himage, D, E, d, e, hD, hE, hd, he, hfactor⟩ := hdata
  have hAssembly :=
    segmentDiagram_of_reversalFactorization hC ψ ν (B := B) (C := C) π hπ J w' w σ θ μ s
      D E hD hE d hd e he
  obtain ⟨h₂image, hcomm, h₄hol, hNhol, hAt⟩ := hAssembly hfactor h₆ h₂ h₄ himage
  refine ⟨E, ⟨e, he⟩, hE, h₂image, ?_, h₁, h₂, h₃, h₄hol, h₅, hNhol, ?_⟩
  · intro t _ _ _ _ _ _ A₁ A₂ A₃ A₄ A₅ Aσ hA₁ hA₂ hA₃ hA₄ hA₅ hAσ
    obtain ⟨h₃eq, h₅eq, hNeq⟩ := hcomm t A₁ A₂ A₃ A₄ A₅ Aσ hA₁ hA₂ hA₃ hA₄ hA₅ hAσ
    exact ⟨fun f g => congrArg (fun A => inducedEval (A f) g) h₃eq.symm,
      fun f g => congrArg (fun A => inducedEval (A f) g) h₅eq.symm,
      fun f h hf g => congrArg (fun v => inducedEval v g) (hNeq f h hf)⟩
  · intro A₃ Aσ hA₃ hAσ
    obtain ⟨honto₁, honto₂, hNZ⟩ := hAt A₃ Aσ hA₃ hAσ
    refine ⟨?_, ?_, hNZ⟩
    · intro f
      obtain ⟨h, hf⟩ := honto₁ f
      exact ⟨h, fun g => congrArg (fun v => inducedEval v g) hf⟩
    · intro h
      obtain ⟨f, hf⟩ := honto₂ h
      exact ⟨f, fun g => congrArg (fun v => inducedEval v g) hf⟩

set_option maxHeartbeats 2000000 in
/-- The restricted cocycle and the reversal data give the generic segment diagram. -/
theorem genericSegmentDiagram_of_inputs (hC : NormalizedCocycleStatement.{uF, uV})
    (hI : GenericSegmentDiagramInputsStatement.{uF, uV}) :
    GenericSegmentDiagramStatement.{uF, uV} := by
  intro p hp F ψ ν m n k π hπ ε hε href J hJ σ w' s
    S SJ w π' lam' S₂ ρ lam S₃ wρ wlam H₁ H₂ H₃ H₄ H₅ H₆ ha hb hc
  have hirr (i : Fin (permutedShape S w'⁻¹).length) :
      letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π' i).representation ∧ (π' i).IsAdmissible := by
    have hg := (hπ ((segmentPosition k).symm (w' i)).1).1
    exact ⟨hg.1, hg.2.1⟩
  have hdata : HasSegmentDiagramInputs (B := permutedShape S w'⁻¹) (C := SJ)
      ψ ν π' J w' w σ lam' (fun t => t) s :=
    hI p F ψ ν m n k π hπ ε hε href J hJ σ w' s ha hb hc
  revert H₆ H₅ H₄ H₃ H₂ H₁ wlam wρ S₃ lam ρ S₂
  exact @segmentDiagram_of_inputs.{uF, uV} p hp F hC ψ ν
    _ (permutedShape S w'⁻¹) SJ π' hirr J w' w σ (Fin m) _ lam' (fun t => t) s hdata

end Langlands.NormalizedIntertwining
