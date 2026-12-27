import Langlands.Endoscopy.Rigid.CommonTorsionObject
import Langlands.Endoscopy.Rigid.CentralTorusRoots
import Langlands.Endoscopy.TransferFactor.GaloisTwistRootDivisibility
import Langlands.Endoscopy.TransferFactor.DeltaIDeltaIIIOneTransportProof
import Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof

/-! # The Galois-twist condition for two admissible choices

Let `c`, `c'` be admissible choices for the quasi-split group `G` and the endoscopic group `H`,
with conjugating isomorphisms `e`, `e'`, `e_H`, `e'_H` compatible with `ℓ`, and let `S₁`, `S₂` be
the tori of two objects `X₁`, `X₂` of Kaletha's category `𝒯` with isomorphisms
`φ₁ : T → S₁`, `φ₂ : T' → S₂` over `F`. The homomorphism `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹ : S₂_K → S₁_K`
and a dual element `ṡ₁` of `X₁` restricting to `s_T` through `φ₁` satisfy the triviality
hypothesis of `exists_commonTorsionObject`, for any set `P` of pairs of `K`-points whose second
components are central in `G(K)` through a maximal torus `S₂ → G` that is conjugate to `T'`.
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

/-- The `K`-point of `S'_K` corresponding to the image of a `K`-point under `g : S → S'` is the
image under `g_K` of the corresponding point of `S_K`. -/
theorem basePointsEquiv_symm_affinePointsTarget {S S' : CommGroupScheme (Spec (CommRingCat.of F))}
    (g : S ⟶ S') (y : affinePoints S.toGrp (CommAlgCat.of F K)) :
    (basePointsEquiv F K S').symm
        (affinePointsTarget S.toGrp (CommGroupScheme.groupHom g) (CommAlgCat.of F K) y) =
      rationalPoints.map (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map g))
        ((basePointsEquiv F K S).symm y) := by
  obtain ⟨x, rfl⟩ := (basePointsEquiv F K S).surjective y
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_eq]
  exact (GaloisPointComparison.baseChangeCoeffEquiv_map F K (CommGroupScheme.groupHom g) x).symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}

/-- **The Galois-twist condition of `exists_commonTorsionObject`.** Let `c`, `c'` be admissible
choices whose embeddings are isomorphisms. Let `e`, `e'` be isomorphisms of the pinned torus
of `G` onto `T_K`, `T'_K` and `e_H`, `e'_H` conjugating isomorphisms with
`f_* e_H = e ∘ ℓ` and `f'_* e'_H = e' ∘ ℓ`, `φ₁ : T → S₁` and `φ₂ : T' → S₂` isomorphisms over
`F` onto the tori of objects `X₁`, `X₂` of `𝒯`, and `ṡ₁` a dual element of `X₁` with
`ṡ₁(q_* λ) = s_T(φ₁⁻¹ λ)`. Let `i_{S₂} : S₂ → G` satisfy `i_{S₂}(φ₂ t) = y⁻¹ i_{T'}(t) y` on
`K`-points, and let `P` be a set of pairs of `K`-points whose second components have central
image under `i_{S₂}`. Then for `φ = φ₁ ∘ e ∘ e'⁻¹ ∘ φ₂⁻¹`, every `x` with
`k x = φ ∘ σ(ν₂) - σ(φ ∘ ν₂)`, where `k ≠ 0` divides the pairings of `ν₂` with all characters of
`S₂_K` trivial on the second components of `P`, satisfies `ṡ₁(q_* x) = 1`. -/
theorem galoisTwist_condition [IsAlgClosed K] [Smooth H.X.hom]
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hG : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G (CommAlgCat.of F F)}
    {c c' : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    [IsIso c.embedding] [IsIso c'.embedding] {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {e : dG.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus}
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
    {X₁ X₂ : TorusObject F} (φ₁ : c.torus ≅ X₁.S) (φ₂ : c'.torus ≅ X₂.S)
    {iS₂ : X₂.S.toGrp ⟶ G} {y₂ : affinePoints G (CommAlgCat.of F K)}
    (hφ₂ : ∀ t : affinePoints c'.torus.toGrp (CommAlgCat.of F K),
      affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K)
          (affinePointsTarget c'.torus.toGrp (CommGroupScheme.groupHom φ₂.hom)
            (CommAlgCat.of F K) t) =
        y₂⁻¹ * affinePointsTarget c'.torus.toGrp c'.inclusion (CommAlgCat.of F K) t * y₂)
    (s₁ : TorusDualPlus (K := K) X₁)
    (hs₁ : ∀ lam : Ylat F K X₁.S,
      s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (latticeMap X₁.q lam))) =
        c.sT (Multiplicative.ofAdd
          (lam ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv)))
    (P : Set (affinePoints X₁.S.toGrp (CommAlgCat.of F K) ×
      affinePoints X₂.S.toGrp (CommAlgCat.of F K)))
    (hPc : ∀ y ∈ P, affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K) y.2 ∈
      Subgroup.center (affinePoints G (CommAlgCat.of F K)))
    (σ : K ≃ₐ[F] K) (ν₂ : Ylat F K X₂.S) (k : ℤ) (x : Ylat F K X₁.S) (hk0 : k ≠ 0)
    (hdiv : ∀ ψ : characterLattice (baseChanged F K X₂.S),
      (∀ y ∈ P, rationalCharacterEval ((rationalCharacters.equivCharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj X₂.S)).symm ψ)
          ((basePointsEquiv F K X₂.S).symm y.2) = 1) →
        k ∣ latticePairing (baseChanged F K X₂.S) ψ ν₂)
    (hx : k • x = LocalDuality.torusAction F K X₂.S σ ν₂ ≫
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) -
        LocalDuality.torusAction F K X₁.S σ (ν₂ ≫
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom))) :
    s₁ (Multiplicative.ofAdd (YbarPlus.mk (K := K) X₁.q (latticeMap X₁.q x))) = 1 := by
  rw [hs₁]
  obtain ⟨b, hbν⟩ : ∃ b, b ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding =
      ν₂ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv :=
    ⟨_ ≫ inv ((CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding), by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  refine sT_eq_one_of_galoisTwist_of_dvd_roots (e := e) (e' := e') (eH := eH) (eH' := eH')
    hdata hc hc' heH heH' hℓ hℓ' σ b hk0 (fun χ hχ => ?_) _ ?_
  · -- divisibility for the roots of `T'`, from the centrality of `P`
    rw [hbν, latticePairing_comp_hom]
    refine hdiv _ (fun y hy => ?_)
    rw [rationalCharacterEval_comp_baseChange, ← basePointsEquiv_symm_affinePointsTarget]
    refine rationalCharacterEval_root_eq_one_of_mem_center hG c'.inclusion _ ?_ hχ
    have ht : affinePointsTarget c'.torus.toGrp (CommGroupScheme.groupHom φ₂.hom)
        (CommAlgCat.of F K) (affinePointsTarget X₂.S.toGrp (CommGroupScheme.groupHom φ₂.inv)
          (CommAlgCat.of F K) y.2) = y.2 := affinePointsTarget_inv_hom φ₂.symm y.2
    have h1 := hφ₂ (affinePointsTarget X₂.S.toGrp (CommGroupScheme.groupHom φ₂.inv)
      (CommAlgCat.of F K) y.2)
    rw [ht] at h1
    have h2 : affinePointsTarget c'.torus.toGrp c'.inclusion (CommAlgCat.of F K)
        (affinePointsTarget X₂.S.toGrp (CommGroupScheme.groupHom φ₂.inv) (CommAlgCat.of F K)
          y.2) =
        y₂ * affinePointsTarget X₂.S.toGrp iS₂ (CommAlgCat.of F K) y.2 * y₂⁻¹ := by
      rw [h1]; group
    rw [h2, Subgroup.mem_center_iff.mp (hPc y hy) y₂, mul_assoc, mul_inv_cancel, mul_one]
    exact hPc y hy
  · -- the Galois difference, transported to `T`
    have e₁ : ∀ z : Ylat F K X₂.S,
        cocharacterLattice.galoisRepresentation F K X₂.S σ z ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv =
          cocharacterLattice.galoisRepresentation F K c'.torus σ
            (z ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv) :=
      fun z => (cocharacterLattice.galoisRepresentation_postcompose F K φ₂.inv σ z).symm
    have e₂ : ∀ z : Ylat F K X₁.S,
        cocharacterLattice.galoisRepresentation F K X₁.S σ z ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv =
          cocharacterLattice.galoisRepresentation F K c.torus σ
            (z ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv) :=
      fun z => (cocharacterLattice.galoisRepresentation_postcompose F K φ₁.inv σ z).symm
    have hφφ : (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom ≫
        (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have hx2 : k • x = cocharacterLattice.galoisRepresentation F K X₂.S σ ν₂ ≫
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom) -
        cocharacterLattice.galoisRepresentation F K X₁.S σ (ν₂ ≫
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom)) := hx
    have h3 : (ν₂ ≫ ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫
          e.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom)) ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv =
        (ν₂ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv) ≫ e'.inv ≫
          e.hom := by
      simp only [Category.assoc, hφφ, Category.comp_id]
    have h4 : (cocharacterLattice.galoisRepresentation F K X₂.S σ ν₂ ≫
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv ≫ e'.inv ≫ e.hom ≫
            (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.hom)) ≫
          (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₁.inv =
        cocharacterLattice.galoisRepresentation F K c'.torus σ
            (ν₂ ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map φ₂.inv) ≫
          e'.inv ≫ e.hom := by
      simp only [Category.assoc, hφφ, Category.comp_id]
      rw [← Category.assoc, e₁]
    rw [hbν, ← Preadditive.zsmul_comp, hx2, Preadditive.sub_comp, e₂, h3, h4]

end Langlands.Endoscopy.Rigid
