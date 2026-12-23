import Langlands.Endoscopy.TransferFactor.ToralRelativeStatements
import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # Properties of the relative transfer factor for quasi-split groups, with a Weil-type group

Statements of Langlands–Shelstad, *On the definition of transfer factors*, Theorem 3.7.A,
Lemma 4.1.A and Lemma 4.1.C, for the factor `deltaZero` of a quasi-split group, as in
`Langlands.Endoscopy.TransferFactor.ToralRelativeStatements`, but with conditions on the fixed
data that the Weil group `W_F` with its map `W_F → Γ` satisfies: `W` is a topological group and
`q : W → Γ` is continuous with dense image, instead of surjective. The dual groups `Ĝ` and `Ĥ`
are moreover the complex points of pinned connected reductive groups (`Cover.PinnedDualGroup`)
with pinned Weil sections.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

section Data

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n}

/-- The fixed data of the transfer factor of a quasi-split group satisfy the conditions of
Langlands–Shelstad §§1–3: `W` is a topological group and `q : W → Γ` is continuous for the Krull
topology on `Γ = Gal(K/F)`, with dense image (as for the Weil group, whose image in `Γ` is dense
and not all of `Γ`); `G` and `H` are connected reductive; `dG`, `dH` and `dsc` are
`F`-splittings; `pair` and `art` have the properties of the Langlands correspondence for tori
(`Toral.IsTorusCorrespondence`); `Ĝ = L.dual` is the group of complex points of a pinned complex
dual group of `(G, dG)` (`Cover.PinnedDualGroup`) whose torus and simple root embeddings are `jG`
and `x₀`, and `s₀` is a pinned Weil section for it (`Cover.IsPinnedWeilSection`) preserving the
Γ-splitting `(jG, x₀)` of `ᴸG` (`IsLGroupSplitting`); likewise `Ĥ = 𝓗 ∩ Ĝ`, for `𝓗 = D.group`,
is the group of complex points of a pinned complex dual group of `(H, dH)` with torus embedding
`jH` and simple root embeddings `xH`, with pinned Weil section `sH`, which makes `𝓗` the L-group
of `H`; and the two tori correspond under `ℓ`, with `ξ(B̂_H) ⊆ B̂` (`IsCompatibleDualTori`). -/
structure IsQuasiSplitTransferData (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ : AlgebraicFundamentalGroup.Choice F G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] (dsc : GaloisPinningData F K a₀.cover)
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
      cocharacterLattice dG.toSplitPinning.torus)
    (pair : TorusPairingFamily F K W) (art : Subgroup W → W → Kˣ)
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n) : Prop where
  topologicalGroup : IsTopologicalGroup W
  continuous : Continuous q
  denseRange : DenseRange q
  reductive : IsConnectedReductive G
  reductiveH : IsConnectedReductive H
  rational : IsRationalSplitting dG ∧ IsRationalSplitting dH ∧ IsRationalSplitting dsc
  correspondence : Toral.IsTorusCorrespondence F K q art pair
  dualG : ∃ (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (x₀ : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (Ĝ : Cover.PinnedDualGroup dG.toSplitPinning.rootDatum dG.toSplitPinning.base
      L.toMatrixLGroup),
    Cover.IsPinnedWeilSection (q := { q with continuous_toFun := continuous }) (D := Ĝ) (s := s₀) ∧
      jG = Ĝ.torusEmbedding ∧ x₀ = Ĝ.rootEmbedding ∧
      IsLGroupSplitting L.group dG q jG x₀ s₀ ∧ IsCompatibleDualTori dG dH jG jH ℓ
  dualH : ∃ (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (hH : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (D.group : Set (ComplexGL L.n × W))))
    (Ĥ : Cover.PinnedDualGroup dH.toSplitPinning.rootDatum dH.toSplitPinning.base
      ⟨L.n, D.group, hH⟩),
    Cover.IsPinnedWeilSection (q := { q with continuous_toFun := continuous }) (D := Ĥ) (s := sH) ∧
      jH = Ĥ.torusEmbedding ∧ xH = Ĥ.rootEmbedding ∧ IsLGroupSplitting D.group dH q jH xH sH

end Data

/-- Langlands–Shelstad, Theorem 3.7.A and the remark after it, for quasi-split `G`: for a strongly
regular `γ_G`, the factor `Δ_0(γ_H, γ_G) = Δ_I Δ_II Δ_III₁ Δ_III₂ Δ_IV` does not depend on the
admissible choices (admissible embedding, `a`-data, χ-data, Borel subgroups and Γ-splittings).
-/
def DeltaZeroIndependenceStatement : Prop :=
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
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH : affinePoints H (CommAlgCat.of F F)) (γG : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c' →
      deltaZero D q a₀ dsc pair s₀ sH v γG c = deltaZero D q a₀ dsc pair s₀ sH v γG c'

/-- Langlands–Shelstad, Theorem 3.7.A, for quasi-split `G`: for strongly regular `γ_G` and
`γ̄_G`, the relative factor `Δ(γ_H, γ_G; γ̄_H, γ̄_G)` does not depend on the admissible choices
for the two pairs. -/
def RelativeFactorIndependenceStatement : Prop :=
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
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F)) (γG γG' : affinePoints G (CommAlgCat.of F F))
      (r r' : ℂ),
      IsStronglyRegularPoint F K γG → IsStronglyRegularPoint F K γG' →
      IsRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH γG γH' γG' r →
      IsRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH γG γH' γG' r' →
      r = r'

/-- Langlands–Shelstad, Lemma 4.1.A, for quasi-split `G`: for strongly regular `γ_G¹, γ_G², γ_G³`,
`Δ(γ_H¹, γ_G¹; γ_H², γ_G²) Δ(γ_H², γ_G²; γ_H³, γ_G³) = Δ(γ_H¹, γ_G¹; γ_H³, γ_G³)`. -/
def RelativeFactorTransitivityStatement : Prop :=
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
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH₁ γH₂ γH₃ : affinePoints H (CommAlgCat.of F F))
      (γG₁ γG₂ γG₃ : affinePoints G (CommAlgCat.of F F)) (r₁₂ r₂₃ r₁₃ : ℂ),
      IsStronglyRegularPoint F K γG₁ → IsStronglyRegularPoint F K γG₂ →
      IsStronglyRegularPoint F K γG₃ →
      IsRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH₁ γG₁ γH₂ γG₂ r₁₂ →
      IsRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH₂ γG₂ γH₃ γG₃ r₂₃ →
      IsRelativeFactorValue D q a₀ dsc dG dH ℓ pair art jH s₀ sH v γH₁ γG₁ γH₃ γG₃ r₁₃ →
      r₁₂ * r₂₃ = r₁₃

/-- Langlands–Shelstad, Lemma 4.1.C, for quasi-split `G`: for strongly regular `γ_G`,
`Δ_0(γ_H, γ_G)` depends only on the stable conjugacy class of `γ_H` (conjugacy under `H(K)`) and on
the conjugacy class of `γ_G` under `G(F)`. -/
def DeltaZeroConjugacyStatement : Prop :=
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
    (jH : PinnedDualTorus dH →* ComplexGL L.n) (s₀ sH : W → ComplexGL L.n)
    (v : AbsoluteValue F ℝ),
    Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F)) (γG γG' : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      (∃ h : affinePoints H (CommAlgCat.of F K),
        GaloisPoint.extend F K H γH' = h * GaloisPoint.extend F K H γH * h⁻¹) →
      (∃ g : affinePoints G (CommAlgCat.of F F), γG' = g * γG * g⁻¹) →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c' →
      deltaZero D q a₀ dsc pair s₀ sH v γG c = deltaZero D q a₀ dsc pair s₀ sH v γG' c'

end Langlands.Endoscopy.TransferFactor.Weil
