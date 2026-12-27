import Langlands.Endoscopy.Rigid.ChoiceCommonTorsion

/-! # A common object of `𝒯` for two admissible choices

Let `c`, `c'` be admissible choices with conjugating isomorphisms `e`, `e'`, `e_H`, `e'_H`
compatible with `ℓ`, and let `X₁ = [Z₁ → S₁]`, `X₂ = [Z₂ → S₂]` be objects of Kaletha's category
`𝒯` whose tori are identified over `F` with the tori of `c`, `c'` and whose centres map to one
central subgroup of `G`. This module applies `exists_commonTorsionObject` to the comparison
`φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹ : S₂_K → S₁_K`, the set `centralPointPairs` and the refined endoscopic
elements `ṡ₁`, `ṡ₂` transported to `S̄₁`, `S̄₂`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
  [IsAffineHom XH.Gbar.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K XH.G}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

/-- **A common object of `𝒯` for two admissible choices.** Let `c`, `c'` be admissible choices
whose embeddings are isomorphisms, `e`, `e'` (resp. `e_H`, `e'_H`) conjugation by `h`, `h'` (resp.
`h_H`, `h'_H`) from the pinned tori onto their tori, with `f_* e_H = e ∘ ℓ` and `f'_* e'_H = e' ∘ ℓ`.
Let `X₁`, `X₂` be valid objects of `𝒯` with `z_{Xᵢ} ≫ i_{Sᵢ} = ζᵢ ≫ z` for a central `z : Z → G`,
the maps `i_{Sᵢ} : Sᵢ → G` injective on `K`-points, and `φ₁ : T ≅ S₁`, `φ₂ : T' ≅ S₂`
isomorphisms over `F` with `i_{Sᵢ}(φᵢ t) = yᵢ⁻¹ i(t) yᵢ`. Let `j̄ᵢ : S̄ᵢ → H̄` be compatible with the
embeddings, `ṡ₁`, `ṡ₂` the images of `ṡ` for `j̄₁`, `j̄₂`, and assume `ṡ₁(q₁_* λ) = s_T(φ₁⁻¹ λ)`.
Then the conclusion of `exists_commonTorsionObject` holds for
`φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹`, `P = centralPointPairs K i_{S₁} i_{S₂}`, `ṡ₁` and `ṡ₂`. -/
theorem exists_commonTorsionObject_of_choices [CharZero F] [IsAlgClosed K] [Smooth XH.G.X.hom]
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hG : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    {γH γH' : affinePoints XH.G (CommAlgCat.of F F)} {γG γG' : affinePoints G (CommAlgCat.of F F)}
    {c c' : QuasiSplitChoice F K L G XH.G}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    [IsIso c.embedding] [IsIso c'.embedding] {h h' : affinePoints G (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus}
    (he : IsConjugatingIso dG c.inclusion h e) (he' : IsConjugatingIso dG c'.inclusion h' e')
    {hH hH' : affinePoints XH.G (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding =
        ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding =
        ℓ y ≫ e'.hom)
    {X₁ X₂ : TorusObject F} (hX₁ : X₁.IsValid K) (hX₂ : X₂.IsValid K)
    {Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} (hzc : IsCentral z)
    {iS₁ : X₁.S.toGrp ⟶ G} {iS₂ : X₂.S.toGrp ⟶ G} (ζ₁ : X₁.Z ≅ Z) (ζ₂ : X₂.Z ≅ Z)
    (hz₁ : X₁.z ≫ iS₁ = ζ₁.hom ≫ z) (hz₂ : X₂.z ≫ iS₂ = ζ₂.hom ≫ z)
    (hinj₁ : Function.Injective (affinePointsTarget X₁.S.toGrp iS₁ (CommAlgCat.of F K)))
    (hinj₂ : Function.Injective (affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)))
    (φ₁ : c.torus ≅ X₁.S) (φ₂ : c'.torus ≅ X₂.S) {y₁ y₂ : affinePoints G (CommAlgCat.of F K)}
    (hφ₁ : ∀ t : affinePoints c.torus.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₁.S.toGrp iS₁ (CommAlgCat.of F K)
          (affinePointsTarget c.torus.toGrp (CommGroupScheme.groupHom φ₁.hom)
            (CommAlgCat.of F K) t) =
        y₁⁻¹ * affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K) t * y₁)
    (hφ₂ : ∀ t : affinePoints c'.torus.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)
          (affinePointsTarget c'.torus.toGrp (CommGroupScheme.groupHom φ₂.hom)
            (CommAlgCat.of F K) t) =
        y₂⁻¹ * affinePointsTarget c'.torus.toGrp c'.inclusion (CommAlgCat.of F K) t * y₂)
    {hXH : XH.IsValid K} {s : ReductiveDualPlus hXH}
    {jbar₁ : X₁.Sbar.toGrp ⟶ XH.Gbar} {jbar₂ : X₂.Sbar.toGrp ⟶ XH.Gbar}
    (hj₁ : CommGroupScheme.groupHom (c.embedding ≫ φ₁.hom ≫ X₁.q) ≫ jbar₁ =
      c.inclusionH ≫ XH.q)
    (hj₂ : CommGroupScheme.groupHom (c'.embedding ≫ φ₂.hom ≫ X₂.q) ≫ jbar₂ =
      c'.inclusionH ≫ XH.q)
    {sS₁ : TorusDualPlus (K := K) X₁} {sS₂ : TorusDualPlus (K := K) X₂}
    (hsS₁ : IsTransportedRefinement hXH s X₁ jbar₁ sS₁)
    (hsS₂ : IsTransportedRefinement hXH s X₂ jbar₂ sS₂)
    (hs₁ : ∀ lam : Ylat F K X₁.S,
      sS₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (latticeMap X₁.q lam))) =
        c.sT (Multiplicative.ofAdd
          (lam ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv))) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (p : CommGroupScheme.prod X₁.S X₂.S ⟶ V)
      (N : ℕ) (fbar₁ : X₁.Sbar ⟶ V) (g₁ : X₁.Z ⟶ (torusTorsionObject V N).Z)
      (fbar₂ : X₂.Sbar ⟶ V) (g₂ : X₂.Z ⟶ (torusTorsionObject V N).Z)
      (ρ : baseChanged F K V ⟶ baseChanged F K X₁.S)
      (s' : TorusDualPlus (K := K) (torusTorsionObject V N)),
      IsTorus V.toGrp ∧ 0 < N ∧
      X₁.z ≫ CommGroupScheme.groupHom (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) =
        g₁ ≫ (torusTorsionObject V N).z ∧
      X₁.q ≫ fbar₁ = (CommGroupScheme.prodInl X₁.S X₂.S ≫ p) ≫ (torusTorsionObject V N).q ∧
      X₂.z ≫ CommGroupScheme.groupHom (CommGroupScheme.prodInr X₁.S X₂.S ≫ p) =
        g₂ ≫ (torusTorsionObject V N).z ∧
      X₂.q ≫ fbar₂ = (CommGroupScheme.prodInr X₁.S X₂.S ≫ p) ≫ (torusTorsionObject V N).q ∧
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map p ≫ ρ =
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (CommGroupScheme.prodFst X₁.S X₂.S) +
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map
            (CommGroupScheme.prodSnd X₁.S X₂.S) ≫
            ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
              (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) ∧
      (∀ x ∈ centralPointPairs K iS₁ iS₂, affinePointsTarget X₁.S.toGrp
            (CommGroupScheme.groupHom (CommGroupScheme.prodInl X₁.S X₂.S ≫ p))
            (CommAlgCat.of F K) x.1 *
          affinePointsTarget X₂.S.toGrp
            (CommGroupScheme.groupHom (CommGroupScheme.prodInr X₁.S X₂.S ≫ p))
            (CommAlgCat.of F K) x.2 = 1) ∧
      (∀ ν : Ylat F K X₁.Sbar, sS₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q ν)) =
        s' (Multiplicative.ofAdd
          (YbarPlus.mk (K := K) (torusTorsionObject V N).q (latticeMap fbar₁ ν)))) ∧
      (∀ ν : Ylat F K X₂.Sbar, sS₂ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₂.q ν)) =
        s' (Multiplicative.ofAdd
          (YbarPlus.mk (K := K) (torusTorsionObject V N).q (latticeMap fbar₂ ν)))) ∧
      ∀ lam : Ylat F K V, s' (Multiplicative.ofAdd (YbarPlus.mk (K := K) (torusTorsionObject V N).q
          (latticeMap (torusTorsionObject V N).q lam))) =
        c.sT (Multiplicative.ofAdd
          (lam ≫ ρ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv)) := by
  obtain ⟨φb, hφb⟩ := exists_quotientIso_comparison hX₁ hX₂ hzc ζ₁ ζ₂ hz₁ hz₂ hinj₁ hinj₂ he he'
    φ₁ φ₂ hφ₁ hφ₂
  obtain ⟨V, p, N, fbar₁, g₁, fbar₂, g₂, ρ, s', hV, hN, hz₁', hq₁', hz₂', hq₂', hρ, hP', hs₁',
      hs₂', hs'⟩ :=
    exists_commonTorsionObject hX₁ hX₂ _ (centralPointPairs K iS₁ iS₂)
      (fun σ x hx => centralPointPairs_smul iS₁ iS₂ σ x hx)
      (fun x hx => centralPointPairs_comparison he he' φ₁ φ₂ hφ₁ hφ₂ hinj₁ x hx)
      φb.hom hφb sS₁ sS₂
      (transportedRefinement_quotient_comparison heH heH' hℓ hℓ' hX₂ φ₁ φ₂ hj₁ hj₂ hsS₁ hsS₂
        φb hφb)
      (fun σ ν₂ k x hk0 hdiv hx => galoisTwist_condition hdata hG hc hc' heH heH' hℓ hℓ' φ₁ φ₂
        hφ₂ sS₁ hs₁ _ (fun y hy => hy.1) σ ν₂ k x hk0 hdiv hx)
  refine ⟨V, p, N, fbar₁, g₁, fbar₂, g₂, ρ, s', hV, hN, hz₁', hq₁', hz₂', hq₂', hρ, hP', hs₁',
    hs₂', fun lam => ?_⟩
  rw [hs']
  have h := hs₁ (lam ≫ ρ)
  rw [latticeMap_apply] at h
  simpa only [Category.assoc] using h

end Langlands.Endoscopy.Rigid
