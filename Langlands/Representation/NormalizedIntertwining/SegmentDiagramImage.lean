import Langlands.Representation.NormalizedIntertwining.GenericSegmentInputs
import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.Classification.JuxtaposedJacquetImage

/-!
# The image in the square-integrable segment diagram

The commuting diagram identifies the ranges of its full segment operator and
its operator on the product of the segment heads. When the latter product is
irreducible, the nonzero map on it identifies it with the common range.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

theorem exists_valueAt {T : F.TopologicalData} {N : ℕ} {B B' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
    {ι : Type} [Fintype ι] {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} {H : RationalFamily π π' θ θ' → Prop}
    {s : ι → ℂ} (h : IsHolomorphicAt H s) : ∃ A, IsValueAt H s A := by
  obtain ⟨P, hP, hreg⟩ := h
  exact ⟨P.value s, P, hP, hreg, rfl⟩

theorem inducedEval_ext {T : F.TopologicalData} {N : ℕ} {B : BlockShape N}
    {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ} {f f' : induced T B π s}
    (h : ∀ g, inducedEval f g = inducedEval f' g) : f = f' :=
  Subtype.ext (Subtype.ext (funext h))

private theorem rangeEquiv_of_eval_image {T : F.TopologicalData} {N : ℕ}
    {B C D D' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {J : Blocks.{uF, uV} T C}
    {ρ : Blocks.{uF, uV} T D} {ρ' : Blocks.{uF, uV} T D'}
    {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    {v : Fin D.length → ℂ} {v' : Fin D'.length → ℂ}
    (A : InducedMap T B π s (B' := D) ρ v)
    (A' : InducedMap T C J t (B' := D') ρ' v')
    (hD : D = D') (hρ : HEq ρ ρ') (hv : HEq v v')
    (hinj : Function.Injective A')
    (h₁ : ∀ f, ∃ h, ∀ g, HEq (inducedEval (A f) g) (inducedEval (A' h) g))
    (h₂ : ∀ h, ∃ f, ∀ g, HEq (inducedEval (A f) g) (inducedEval (A' h) g)) :
    letI := T.topology
    Nonempty (A.range.toRepresentation.Equiv (induced T C J t).representation) := by
  let := T.topology
  subst D'
  cases eq_of_heq hρ
  cases eq_of_heq hv
  have hrange : A.range = A'.range := by
    apply Subrepresentation.toSubmodule_injective
    ext z
    change (∃ f, A f = z) ↔ (∃ h, A' h = z)
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨h, hh⟩ := h₁ f
      exact ⟨h, (inducedEval_ext fun g => eq_of_heq (hh g)).symm⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨f, hf⟩ := h₂ h
      exact ⟨f, inducedEval_ext fun g => eq_of_heq (hf g)⟩
  rw [hrange]
  exact ⟨(Classification.JuxtaposedShuffle.rangeEquivOfInjective A' hinj).symm⟩

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- If induction of the heads in the diagram is irreducible, the value of the full
operator at the diagram's parameter point has that product as its image. -/
theorem segmentDiagram_image (hD : SquareIntegrableSegmentDiagramStatement.{uF, uV})
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {m : ℕ} (n k : Fin m → ℕ)
    (δ : letI := F.canonicalTopologicalData.topology
      ∀ l, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n l + 1) F.Carrier))
    (hδ : ∀ l, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ l).representation ∧ IsUnitarizable (δ l).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ l).representation)
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i, ∃ A, IsNormalizedValue F ψ ν
        (B := BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos)
        Fin.revPerm (fun _ => δ i) (fun j => (((k i : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
      letI := F.canonicalTopologicalData.topology
      Nonempty (A.range.toRepresentation.Equiv (J i).representation))
    (σ w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) (s : Fin m → ℂ) :
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    let S := segmentShape n k
    let π' := permutedBlocks (B := S) w'⁻¹ (segmentBlocks T k δ)
    let lam' := fun t => permutedParameter (B := S) w'⁻¹ (segmentParameter k t)
    let τ := σ * segmentReversal k * w'
    (∀ i j : Fin (∑ l, (k l + 1)), i < j → -1 < (lam' s i - lam' s j).re) →
    (∀ (i : Fin m) (c d : Fin (k i + 1)), c < d →
      σ (segmentPosition k ⟨i, c⟩) < σ (segmentPosition k ⟨i, d⟩)) →
    (∀ i j : Fin m, i < j → -1 < (s i - s j).re) →
    Representation.IsIrreducible (induced T (segmentBlockShape n k) J s).representation →
    ∀ A, IsNormalizedValue F ψ ν τ π' (lam' s) A →
      Nonempty (A.range.toRepresentation.Equiv
        (induced T (segmentBlockShape n k) J s).representation) := by
  intro T S π' lam' τ ha hb hc hirr A hA
  let := T.topology
  let c (i : Fin S.length) : ℂ :=
    let x := (segmentPosition k).symm (w' i)
    (((k x.1 : ℝ) / 2 - (x.2 : ℕ) : ℝ) : ℂ)
  let e (i : Fin S.length) (j : Fin m) : ℤ :=
    if ((segmentPosition k).symm (w' i)).1 = j then 1 else 0
  have haff (t : Fin m → ℂ) : lam' t = fun i => c i + ∑ j, (e i j : ℂ) * t j := by
    funext i
    let l := ((segmentPosition k).symm (w' i)).1
    change c i + t l = c i + ∑ j, (e i j : ℂ) * t j
    apply congrArg (c i + ·)
    symm
    rw [Finset.sum_eq_single l]
    · simp [e, l]
    · intro j _ hj
      simp [e, show l ≠ j from Ne.symm hj, l]
    · simp
  obtain ⟨P, hP, hreg, rfl⟩ := hA
  have hres := isValueAt_restricted_of_isRegularAt hP lam' c e haff hreg
  unfold SquareIntegrableSegmentDiagramStatement at hD
  have hDiagram := @hD p ‹Fact p.Prime› F ψ ν m n k δ hδ J hJ σ w' s
  have hOut := hDiagram ha hb hc
  rcases hOut with ⟨E, _, _, _, hcomm, h₁, h₂, h₃, h₄, h₅, hN, hsmall⟩
  obtain ⟨A₁, hA₁⟩ := exists_valueAt h₁
  obtain ⟨A₂, hA₂⟩ := exists_valueAt h₂
  obtain ⟨A₃, hA₃⟩ := exists_valueAt h₃
  obtain ⟨A₄, hA₄⟩ := exists_valueAt h₄
  obtain ⟨Aσ, hAσ⟩ := exists_valueAt hN
  obtain ⟨h₃eq, h₅eq, hfac⟩ :=
    hcomm s h₁ h₂ h₃ h₄ h₅ hN A₁ A₂ A₃ A₄ (P.value (lam' s)) Aσ
      hA₁ hA₂ hA₃ hA₄ hres hAσ
  obtain ⟨honto₁, honto₂, hNZ⟩ := hsmall A₃ Aσ hA₃ hAσ
  let := hirr
  have hinj : Function.Injective Aσ :=
    (Representation.IsIrreducible.injective_or_eq_zero Aσ).resolve_right hNZ
  let B₀ := permutedShape (segmentShape n k) w'⁻¹
  let B₁ := permutedShape B₀ w'
  let B₂ := permutedShape B₁ (segmentReversal k)
  let B₅ := permutedShape B₀ τ
  let Bσ := permutedShape B₂ σ
  let ρ₅ := permutedBlocks (B := B₀) τ π'
  let ρσ := permutedBlocks (B := B₂) σ
    (permutedBlocks (B := B₁) (segmentReversal k) (permutedBlocks (B := B₀) w' π'))
  let t₅ := permutedParameter (B := B₀) τ (lam' s)
  let tσ := permutedParameter (B := B₂) σ
    (permutedParameter (B := B₁) (segmentReversal k)
      (permutedParameter (B := B₀) w' (lam' s)))
  let π₀ := permutedBlocks (B := segmentShape n k) w'⁻¹
    (segmentBlocks F.canonicalTopologicalData k δ)
  let s₀ := id ((fun t => permutedParameter (B := segmentShape n k) w'⁻¹ (segmentParameter k t)) s)
  have hRange := @rangeEquiv_of_eval_image.{uF, max uF uV} p _ F F.canonicalTopologicalData _
    B₀ (segmentBlockShape n k) B₅ Bσ π₀ J ρ₅ ρσ s₀ s t₅ tσ
    (P.value (lam' s)) Aσ
  refine hRange ?_ ?_ ?_ hinj ?_ ?_
  · rfl
  · rfl
  · rfl
  · intro f
    have hf := honto₁ f
    refine Exists.elim hf ?_
    intro h hfh
    refine ⟨h, fun g => ?_⟩
    have hE : E s h = A₂ (A₁ f) :=
      Subtype.ext (Subtype.ext (funext fun x => (hfh x).trans (h₃eq f x)))
    exact heq_of_eq ((h₅eq f g).trans (hfac (A₁ f) h hE g).symm)
  · intro h
    have hh := honto₂ h
    refine Exists.elim hh ?_
    intro f hfh
    refine ⟨f, fun g => ?_⟩
    have hE : E s h = A₂ (A₁ f) :=
      Subtype.ext (Subtype.ext (funext fun x => (hfh x).trans (h₃eq f x)))
    exact heq_of_eq ((h₅eq f g).trans (hfac (A₁ f) h hE g).symm)

end Langlands.NormalizedIntertwining
