import Langlands.Endoscopy.TransferFactor.Relative

/-! # Properties of the relative transfer factor for quasi-split groups (statements)

Statements of Langlands–Shelstad, *On the definition of transfer factors*, Theorem 3.7.A,
Lemma 4.1.A and Lemma 4.1.C, for the factor `deltaZero` of a quasi-split group: independence of
the auxiliary choices, transitivity, and dependence only on the stable class of `γ_H` and the
`G(F)`-conjugacy class of `γ_G`. The Langlands correspondence for tori is an input `pair`;
`IsTorusCorrespondence` lists the properties of it that LS use.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Correspondence

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- The map `X_*(T_K) → X_*(T'_K)` of cocharacter lattices induced by a homomorphism `f : T → T'`
of commutative group schemes over `F`. -/
def cocharacterMap {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ T') :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :=
  Preadditive.rightComp _ ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)

variable {W : Type u} [Group W] (q : W →* (K ≃ₐ[F] K))

/-- The properties of the Langlands correspondence for tori `pair` (with `art` giving the
reciprocity maps of local class field theory) used by Langlands–Shelstad in §3.5:
* `pairing`: each cocycle of `W` in `T̂` gives a character of `T(F)`, multiplicatively in the
  cocycle, and coboundaries give the trivial character;
* `natural`: functoriality for homomorphisms `f : T → T'` of tori over `F` (Borel, *Automorphic
  L-functions*, §9);
* `orbit`: the value on the cocycle `w ↦ ∏ᵢ ζ_α(v₀(uᵢ(w))) ⊗ σᵢ⁻¹α` of LS (2.5) attached to a
  character `ζ_α ∘ art` of `W_{+α}`: it is `ζ_α(α(γ))` for an asymmetric `α`, and `ζ_α(d)` for a
  symmetric `α` when `ζ_α` is trivial on `F_{±α}^×`, where `α(γ) = d / τ(d)` with `d ∈ F_α^×`
  (the proof of LS Lemma 3.5.A, which uses functoriality, restriction of scalars and the
  correspondence for `G_m`). -/
structure IsTorusCorrespondence (art : Subgroup W → W → Kˣ) (pair : TorusPairingFamily F K W) :
    Prop where
  pairing : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
    IsTorusPairing q (cocharacterLattice.galoisRepresentation F K T) (pair T)
  natural : ∀ (T T' : CommGroupScheme (Spec (CommRingCat.of F))) (f : T ⟶ T')
    (c : W → Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')) →* ℂˣ),
    IsDualCocycle q (cocharacterLattice.galoisRepresentation F K T') c →
    pair T (fun w => (c w).comp (cocharacterMap F K f).toMultiplicative) =
      (pair T' c).comp (Abelianization.map
        (affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F)))
  orbit : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (α : splitCharacters F K T)
    (S : Finset W) (v₀ v₁ : W) (ζ : splitCharacters F K T → W → ℂˣ) (ζ' : Kˣ → ℂˣ),
    IsRightTransversalIn (pmStabilizer q (characterLattice.galoisRepresentation F K T) α)
      Set.univ (S : Set W) →
    v₀ ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α →
    IsRightTransversalIn (plusStabilizer q (characterLattice.galoisRepresentation F K T) α)
      (pmStabilizer q (characterLattice.galoisRepresentation F K T) α) {v₀, v₁} →
    (∀ x ∈ rootFieldUnits (characterLattice.galoisRepresentation F K T) α,
      ∀ y ∈ rootFieldUnits (characterLattice.galoisRepresentation F K T) α,
        ζ' (x * y) = ζ' x * ζ' y) →
    (∀ w ∈ plusStabilizer q (characterLattice.galoisRepresentation F K T) α,
      ζ α w = ζ' (art (plusStabilizer q (characterLattice.galoisRepresentation F K T) α) w)) →
    IsDualCocycle q (cocharacterLattice.galoisRepresentation F K T)
      (orbitCochain q (characterLattice.galoisRepresentation F K T)
        (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) ζ α S v₀ v₁) →
    ∀ γT : affinePoints T.toGrp (CommAlgCat.of F F),
      (¬ IsSymmetric (characterLattice.galoisRepresentation F K T) α →
        pair T (orbitCochain q (characterLattice.galoisRepresentation F K T)
          (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) ζ α S v₀ v₁)
          (Abelianization.of γT) = ζ' (pointValues F K T γT (Multiplicative.ofAdd α))) ∧
      (IsSymmetric (characterLattice.galoisRepresentation F K T) α →
        (∀ x ∈ pmRootFieldUnits (characterLattice.galoisRepresentation F K T) α, ζ' x = 1) →
        ∀ d ∈ rootFieldUnits (characterLattice.galoisRepresentation F K T) α,
          ∀ τ : K ≃ₐ[F] K, characterLattice.galoisRepresentation F K T τ α = -α →
            (pointValues F K T γT (Multiplicative.ofAdd α) : K) = d / τ (d : K) →
            pair T (orbitCochain q (characterLattice.galoisRepresentation F K T)
              (latticePairing ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) ζ α S
                v₀ v₁) (Abelianization.of γT) = ζ' d)

end Correspondence

section Regular

variable (F K : Type u) [Field F] [Field K] [Algebra F K]

/-- `γ_G ∈ G(F)` is strongly regular: its centralizer in `G(K)` is `T(K)` for a maximal torus
`T` of `G` over `F`. -/
def IsStronglyRegularPoint {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (γG : affinePoints G (CommAlgCat.of F F)) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G), IsMaximalTorus i ∧
    ∀ g : affinePoints G (CommAlgCat.of F K),
      g * GaloisPoint.extend F K G γG = GaloisPoint.extend F K G γG * g ↔
        g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range

end Regular

section Data

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n}

/-- The fixed data of the transfer factor of a quasi-split group satisfy the conditions of
Langlands–Shelstad §§1–3: `G` and `H` are connected reductive; `dG`, `dH` and `dsc` are
`F`-splittings; `q : W → Γ` is surjective; `pair` and `art` have the properties of the Langlands
correspondence for tori (`IsTorusCorrespondence`); `s₀` is the section of `ᴸG` preserving a
Γ-splitting whose torus `jG` makes `Ĝ` dual to `G`; `sH` is the section of `𝓗 = D.group`
preserving a Γ-splitting with torus `jH`, which makes `𝓗` the L-group of `H`; and the two tori
correspond under `ℓ`, with `ξ(B̂_H) ⊆ B̂` (`IsCompatibleDualTori`). -/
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
  surjective : Function.Surjective q
  reductive : IsConnectedReductive G
  reductiveH : IsConnectedReductive H
  rational : IsRationalSplitting dG ∧ IsRationalSplitting dH ∧ IsRationalSplitting dsc
  correspondence : IsTorusCorrespondence F K q art pair
  dualG : ∃ (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (x₀ : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n),
    IsLGroupSplitting L.group dG q jG x₀ s₀ ∧ IsCompatibleDualTori dG dH jG jH ℓ
  dualH : ∃ xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n,
    IsLGroupSplitting D.group dH q jH xH sH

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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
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
    IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH →
    ∀ (γH γH' : affinePoints H (CommAlgCat.of F F)) (γG γG' : affinePoints G (CommAlgCat.of F F))
      (c c' : QuasiSplitChoice F K L G H),
      IsStronglyRegularPoint F K γG →
      (∃ h : affinePoints H (CommAlgCat.of F K),
        GaloisPoint.extend F K H γH' = h * GaloisPoint.extend F K H γH * h⁻¹) →
      (∃ g : affinePoints G (CommAlgCat.of F F), γG' = g * γG * g⁻¹) →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c →
      IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c' →
      deltaZero D q a₀ dsc pair s₀ sH v γG c = deltaZero D q a₀ dsc pair s₀ sH v γG' c'

end Langlands.Endoscopy.TransferFactor
