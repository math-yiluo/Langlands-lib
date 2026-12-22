import Langlands.Endoscopy.TransferFactor.RelativeStatements

/-! # Coherence of the χ-data embeddings of Langlands–Shelstad §2.6

For fixed χ-data and a fixed Γ-splitting, LS §2.6 shows that the embedding
`ξ_T : ᴸT → ᴸG, w ↦ r_p(w) n(ω_T(σ)) × w` is a homomorphism and is determined up to
`T̂`-conjugacy. `IsChiEmbeddingCoherent` states both facts for the matrix parts `c` satisfying
`IsChiEmbedding`, and `DeltaIIITwoChoiceCoherenceStatement` asserts them on both sides, `G` and
`H`, for the data of admissible choices.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

universe u v w x y

/-- LS §2.6 for fixed χ-data `χ`, a fixed Γ-splitting `(b, x, s)` and the embedding `j` of the
dual torus: (1) the matrix part `c` of every χ-data embedding is multiplicative,
`c (w w') = c w · c w'`, so `w ↦ (c w, w)` is a homomorphism; (2) the matrix parts `c`, `c'` of
any two χ-data embeddings are conjugate by an element of the dual torus,
`c' w = j h · c w · (j h)⁻¹` for one `h` and all `w`. -/
def IsChiEmbeddingCoherent {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
    {ι : Type v} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (b : P.Base) {Γ : Type y} [Group Γ]
    (ρX : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y) (q : W →* Γ)
    (χ : X → W → ℂˣ) (j : (Multiplicative Y →* ℂˣ) →* ComplexGL n)
    (x : ι → Multiplicative ℂ →* ComplexGL n) (s : W → ComplexGL n) : Prop :=
  (∀ c, IsChiEmbedding grp P b ρX ρY q χ j x s c → ∀ w w', c (w * w') = c w * c w') ∧
    ∀ c c', IsChiEmbedding grp P b ρX ρY q χ j x s c →
      IsChiEmbedding grp P b ρX ρY q χ j x s c' → ∃ h, ∀ w, c' w = j h * c w * (j h)⁻¹

/-- Langlands–Shelstad §2.6, quasi-split `G`, at admissible choices `c` for `(γ_H, γ_G)`: the
χ-data embeddings `ξ_T : ᴸT → ᴸG` and `ξ_{T_H} : ᴸT_H → ᴸH` built from the χ-data of `c`, the
Γ-splittings `(c.base, c.rootHom, s₀)` of `L.group` and `(c.baseH, c.rootHomH, sH)` of
`D.group`, and the dual torus `c.dualTorus` are coherent (`IsChiEmbeddingCoherent`). -/
def DeltaIIITwoChoiceCoherenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (aL : W → ComplexGL L.n) (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n),
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsChiEmbeddingCoherent L.group c.rootDatum c.base
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHom s₀ ∧
        IsChiEmbeddingCoherent D.group c.rootDatumH c.baseH
          (characterLattice.galoisRepresentation F K c.torus)
          (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
          c.rootHomH sH

end Langlands.Endoscopy.TransferFactor
