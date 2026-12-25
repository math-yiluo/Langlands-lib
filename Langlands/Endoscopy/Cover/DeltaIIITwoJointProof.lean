import Langlands.Endoscopy.Cover.QuasiSplitComparison

/-! # The comparison of χ-data embeddings on the inputs of `Δ_III₂`

A cocycle `a` of Langlands–Shelstad §3.5 (`IsDeltaIIITwoCocycle`) comes with matrix parts
`c_G`, `c_H` of χ-data embeddings for `G` and for `H` with `c_H(w) = j(a(w)) c_G(w)`.
`ChiComparisonLaw` on each side, applied to these matrix parts, makes each of them the matrix
part on the Weil section of a twist of the canonical embedding by a genuine character.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Generic
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v w

section Twist

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [TopologicalSpace F] [TopologicalSpace E]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F E T ↥(rootFinset E i)} {C : D.TitsSystem}
  {P : SplitPairing F E T I} {b : P.Base}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (E ≃ₐ[F] E)}
  {art : Subgroup W → W → Eˣ} {L : MatrixLGroup W} {j : SplitDual F E T →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
  {p : D.Gauge} {f : weilPullback (C.cocycle p) q →ₜ* L.group}

/-- Under `ChiComparisonLaw`, for good χ-data `χ` (χ-data, continuous on the fields of
definition) on the roots, the matrix part `c` of a χ-data embedding with χ-data
`w ↦ χ(α, art(w))` is the matrix part on the Weil section of a twist of the canonical embedding
by a genuine character, for some Weil choice. -/
theorem ChiComparisonLaw.exists_chiTwist_of_isChiEmbedding
    (hLaw : ChiComparisonLaw C P b q art L j x s p f)
    {χ : splitCharacters F E T → Eˣ → ℂˣ}
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) χ ∧
      IsContinuousChiDatum (characterLattice.galoisRepresentation F E T) (rootFinset E i) χ)
    {c : W → ComplexGL L.n}
    (hc : IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F E T)
      (torusAction F E T) q.toMonoidHom (weilChi q art χ) j x s c) :
    ∃ (θ : GenuineCharacter D.inl) (A : D.WeilChoice q) (ξ : TorusLHom q L T),
      IsChiTwist C q art L p f χ θ A ξ ∧ HasWeilMatrix q L j ξ c := by
  obtain ⟨-, hLaw⟩ := hLaw
  obtain ⟨⟨θ, hθ, -⟩, hout⟩ := hLaw χ hχ
  obtain ⟨-, -, hfrom, -⟩ := hout θ hθ
  obtain ⟨A, ξ, hξ, hm⟩ := hfrom c hc
  exact ⟨θ, A, ξ, hξ, hm⟩

end Twist

/-- **The comparison on the inputs of `Δ_III₂`.** The matrix parts `c_G`, `c_H` of the χ-data
embeddings for `G` and for `H` carried by a cocycle `a` of LS §3.5, with
`c_H(w) = j(a(w)) c_G(w)`, are the matrix parts on the Weil section of twists of the canonical
embeddings for `G` and for `H` (`ChiComparisonLaw` on each side, `𝓗` as the matrix L-group
`EndoscopicDatum.toMatrixLGroup`). -/
theorem deltaIIITwoJointStatement : DeltaIIITwoJointStatement.{u, v, w} := by
  intro F E _ _ _ _ _ T J JH _ _ G H _ _ iG iH DG CG DH CH P b PH bH W _ _ q art L aL Dat hconn j x
    xH s₀ sH pG fG pH fH hLawG hLawH χ hχG hχH a ha
  obtain ⟨-, -, cG, cH, hG, hH, hrel⟩ := ha
  obtain ⟨θG, AG, ξG, hξG, hmG⟩ := hLawG.exists_chiTwist_of_isChiEmbedding hχG hG
  obtain ⟨θH, AH, ξH, hξH, hmH⟩ := hLawH.exists_chiTwist_of_isChiEmbedding hχH hH
  exact ⟨cG, cH, θG, θH, AG, AH, ξG, ξH, hξG, hmG, hξH, hmH, hrel⟩

end Langlands.Endoscopy.Cover
