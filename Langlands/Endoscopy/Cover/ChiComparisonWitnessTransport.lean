import Langlands.Endoscopy.Cover.QuasiSplitComparison

/-! # The output of the χ-data comparison read on an equivalent family of witnesses

Proof of `ChiComparisonWitnessStatement` of `Langlands.Endoscopy.Cover.QuasiSplitComparison`:

* `ChiComparisonLaw.witness_transport`: the output of `ChiComparisonLaw` at good χ-data `χ`,
  read on any predicate `Witness` equivalent to `classicalMap χ`;
* `chiComparisonWitnessStatement`: the statement itself.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Generic
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v w

section Output

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [TopologicalSpace F] [TopologicalSpace E]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F E T ↥(rootFinset E i)} {C : D.TitsSystem}
  {P : SplitPairing F E T I} {b : P.Base}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (E ≃ₐ[F] E)}
  {art : Subgroup W → W → Eˣ} {L : MatrixLGroup W} {j : SplitDual F E T →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
  {p : D.Gauge} {f : weilPullback (C.cocycle p) q →ₜ* L.group}

/-- The output of `ChiComparisonLaw` for good χ-data `χ`, read on a family `Witness` of matrix
parts that are exactly those of the embeddings `classicalMap χ`: there is a genuine character
`θ` with the χ-data normalization of `χ` such that every witness is the matrix part, on the Weil
section, of a twist of the canonical embedding by `θ`; the matrix part of every such twist is a
witness; and any two witnesses are conjugate under `j(T̂)`. -/
theorem ChiComparisonLaw.witness_transport (hLaw : ChiComparisonLaw C P b q art L j x s p f)
    {χ : splitCharacters F E T → Eˣ → ℂˣ}
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) χ ∧
      IsContinuousChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) χ)
    (Witness : (W → ComplexGL L.n) → Prop)
    (hWitness : ∀ c, Witness c ↔ IsChiEmbedding L.group P b
      (characterLattice.galoisRepresentation F E T) (torusAction F E T) q.toMonoidHom
      (weilChi q art χ) j x s c) :
    ∃ θ, D.HasChiCharacter (χ ∘ Subtype.val) θ ∧
      (∀ c, Witness c → ∃ A ξ, IsChiTwist C q art L p f χ θ A ξ ∧ HasWeilMatrix q L j ξ c) ∧
      (∀ A ξ, IsChiTwist C q art L p f χ θ A ξ → ∃ c, Witness c ∧ HasWeilMatrix q L j ξ c) ∧
      ∀ c c', Witness c → Witness c' →
        ∃ h : SplitDual F E T, ∀ w, c' w = j h * c w * (j h)⁻¹ := by
  obtain ⟨-, hLaw⟩ := hLaw
  obtain ⟨⟨θ, hθ, -⟩, hout⟩ := hLaw χ hχ
  obtain ⟨-, hto, hfrom, hconj, -⟩ := hout θ hθ
  have hW : ∀ c, Witness c → ∃ A ξ, IsChiTwist C q art L p f χ θ A ξ ∧ HasWeilMatrix q L j ξ c :=
    fun c hc => hfrom c ((hWitness c).1 hc)
  refine ⟨θ, hθ, hW, fun A ξ hξ => ?_, fun c c' hc hc' => ?_⟩
  · obtain ⟨c, hc, hm⟩ := hto A ξ hξ
    exact ⟨c, (hWitness c).2 hc, hm⟩
  · obtain ⟨A, ξ, hξ, hm⟩ := hW c hc
    obtain ⟨A', ξ', hξ', hm'⟩ := hW c' hc'
    obtain ⟨h, hh⟩ := hconj A A' ξ ξ' hξ hξ'
    refine ⟨h, fun w => ?_⟩
    have e := hh (weilPoint 1 q 1 w)
    rw [hm' 1 w, hm 1 w] at e
    simpa using congrArg Prod.fst e

end Output

/-- `ChiComparisonWitnessStatement` holds. -/
theorem chiComparisonWitnessStatement : ChiComparisonWitnessStatement.{u, v, w} := by
  intro F E _ _ _ _ _ T I _ G _ i D C P b W _ _ q art L j x s p f hLaw χ hχ Witness hW
  exact hLaw.witness_transport hχ Witness hW

end Langlands.Endoscopy.Cover
