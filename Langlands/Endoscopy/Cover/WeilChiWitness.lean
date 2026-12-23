import Langlands.Endoscopy.Cover.WeilChiRestriction
import Langlands.Endoscopy.Cover.ChiDataComparison

/-! # Applying the χ-data comparison to a given Weil witness -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open LocalDuality TransferFactor Parameter Generic

universe u v w

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v} [Fintype I]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] {i : T.toGrp ⟶ G}
  {D : CoverDatum F K T ↥(rootFinset K i)} {C : D.TitsSystem}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)}
  {art : Subgroup W → W → Kˣ} {L : MatrixLGroup W} {j : SplitDual F K T →* ComplexGL L.n}
  {x : I → Multiplicative ℂ →* ComplexGL L.n} {s : W → ComplexGL L.n}
  {p : D.Gauge} {f : weilPullback (C.cocycle p) q →ₜ* L.group}

/-- For fixed field characters, the same genuine character works for every Weil matrix.
Only equality on the root stabilizers is required of the Weil-side functions. -/
lemma ChiComparisonLaw.restricted_witness
    (h : ChiComparisonLaw C P b q art L j x s p f)
    (hP : IsGaloisRootPairing (characterLattice.galoisRepresentation F K T) (torusAction F K T) P)
    (hR : pairingRootFinset P = rootFinset K i)
    (χ : splitCharacters F K T → Kˣ → ℂˣ)
    (hχ : IsChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (ht : IsContinuousChiDatum (characterLattice.galoisRepresentation F K T) (rootFinset K i) χ)
    (ψ : splitCharacters F K T → W → ℂˣ)
    (he : ∀ α ∈ rootFinset K i, ∀ w ∈ plusStabilizer q.toMonoidHom
      (characterLattice.galoisRepresentation F K T) α, ψ α w = weilChi q art χ α w) :
    ∃ θ : GenuineCharacter D.inl, D.HasChiCharacter (χ ∘ Subtype.val) θ ∧
      ∀ c : W → ComplexGL L.n,
        IsChiEmbedding L.group P b (characterLattice.galoisRepresentation F K T)
          (torusAction F K T) q.toMonoidHom ψ j x s c ↔
          ∃ A ξ, IsChiTwist C q art L p f χ θ A ξ ∧ HasWeilMatrix q L j ξ c := by
  have hres : ∀ α ∈ pairingRootFinset P, ∀ w ∈ plusStabilizer q.toMonoidHom
      (characterLattice.galoisRepresentation F K T) α, ψ α w = weilChi q art χ α w := by
    rw [hR]
    exact he
  obtain ⟨hθ, htw⟩ := h.2 χ ⟨hχ, ht⟩
  obtain ⟨θ, hθ, _⟩ := hθ
  refine ⟨θ, hθ, fun c => ?_⟩
  obtain ⟨_, hfrom, hto, _⟩ := htw θ hθ
  constructor
  · intro hc
    exact hto c (hc.congr_on_stabilizers hP hres)
  · rintro ⟨A, ξ, hξ, hc⟩
    obtain ⟨c', he', hc'⟩ := hfrom A ξ hξ
    have hcc : c' = c := by
      funext w
      exact mul_left_cancel (congrArg Prod.fst ((hc' 1 w).symm.trans (hc 1 w)))
    subst c'
    exact he'.congr_on_stabilizers hP fun α hα w hw => (hres α hα w hw).symm

end Langlands.Endoscopy.Cover
