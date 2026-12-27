import Langlands.Endoscopy.TransferFactor.WeylTwistCorootSpan
import Langlands.Endoscopy.TransferFactor.AdmissibleEmbeddingTransport
import Langlands.GroupScheme.Reductive.RootDatumGaloisRoots
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # `s_T` on Galois twists, from divisibility by the roots of `G`

For admissible choices `c`, `c'` with conjugating isomorphisms `e`, `e'` (for `G`) and `e_H`,
`e'_H` (for `H`) compatible with `ℓ`, the comparison `φ = e ∘ e'⁻¹ : T'_K → T_K` satisfies
`s_T(x) = 1` whenever `k x = σ(ν) φ - σ(ν φ)` for a cocharacter `ν` of `T'_K` whose pairings
with all roots of `T'_K` in `G_K` are divisible by `k ≠ 0`. This is the form of
`sT_galoisTwist_eq_one` with the divisibility hypothesis stated for the roots of `G`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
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

/-- The base change of an affine group scheme is affine. -/
local instance galoisTwistBaseChangeAffine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- **Pinned roots of `H` from roots of `G`.** For admissible choices `c` and a conjugating
isomorphism `e_H` of the pinned torus of `H` onto `T_{H,K}`, if `k` divides the pairings of the
cocharacter `f_* m` of `T_K` with all roots of `T_K` in `G_K`, then `k` divides the pairings of
`e_H⁻¹ m` with all pinned roots of `H`. -/
theorem dvd_pinnedRoot_of_dvd_roots
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    {hH : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH}
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (m : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torusH))
    {k : ℤ}
    (hroots : ∀ χ ∈ roots (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c.inclusion),
      k ∣ latticePairing _ χ
        (m ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding))
    (j : dH.rootIndex) :
    k ∣ dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j)
      (m ≫ eH.inv) := by
  have hsq := ConjugatingIsoRoots.square dH c.inclusionH hH eH heH
  have hP := IsRootDatumOf.torusTransport eH
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso
      ((basePoints F K H).symm hH)) hsq dH.toSplitPinning.isRootDatum
  obtain ⟨a, -, ha⟩ := exists_coroot_eq_of_isQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀
    sH hdata hc _ hP j
  have h1 : dH.toSplitPinning.rootDatum.toLinearMap (dH.toSplitPinning.rootDatum.root j)
      (m ≫ eH.inv) =
      (torusTransportRootDatum eH dH.toSplitPinning.rootDatum).toLinearMap
        ((torusTransportRootDatum eH dH.toSplitPinning.rootDatum).root j) m := by
    rw [torusTransportRootDatum_root]
    have hm : m = cocharacterLattice.congr eH (m ≫ eH.inv) := by
      change m = (m ≫ eH.inv) ≫ eH.hom
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    conv_rhs => rw [hm]
    rw [torusTransportRootDatum_pairing]
  rw [h1, ← ha, hc.rootDatum.1]
  exact hroots _ (hc.rootDatum.2.1 ▸ Set.mem_range_self a)

/-- **`s_T` on Galois twists of the comparison of choices.** Let `c`, `c'` be admissible
choices with `c.embedding` an isomorphism, `e`, `e'` isomorphisms of the pinned torus of `G`
onto `T_K`, `T'_K`, and `e_H`, `e'_H` conjugating isomorphisms
with `e_H f = ℓ e` and `e'_H f' = ℓ e'` on cocharacters, and `φ = e ∘ e'⁻¹ : T'_K → T_K`. Let
`b` be a cocharacter of `T'_{H,K}` and `ν = f'_* b`. If `k ≠ 0` divides the pairing of `ν` with
every root of `T'_K` in `G_K` and `k x = σ(ν) φ - σ(ν φ)`, then `s_T(x) = 1`. -/
theorem sT_eq_one_of_galoisTwist_of_dvd_roots [IsAlgClosed K] [Smooth H.X.hom]
    (hdata : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G (CommAlgCat.of F F)}
    {c c' : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    [IsIso c.embedding] {hH hH' : affinePoints H (CommAlgCat.of F K)}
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
    (σ : K ≃ₐ[F] K)
    (b : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torusH))
    {k : ℤ} (hk0 : k ≠ 0)
    (hroots : ∀ χ ∈ roots (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map c'.inclusion),
      k ∣ latticePairing _ χ
        (b ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding))
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))
    (hx : k • x = cocharacterLattice.galoisRepresentation F K c'.torus σ
          (b ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding) ≫
          e'.inv ≫ e.hom -
        cocharacterLattice.galoisRepresentation F K c.torus σ
          ((b ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding) ≫
            e'.inv ≫ e.hom)) :
    c.sT (Multiplicative.ofAdd x) = 1 := by
  set emb := (CommGroupScheme.baseChange (algebraBaseMap F K)).map c.embedding with hemb
  set emb' := (CommGroupScheme.baseChange (algebraBaseMap F K)).map c'.embedding with hemb'
  -- the comparison `φ = e ∘ e'⁻¹` on cocharacters coming from `T'_{H,K}`
  have hCI : ∀ b' : cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c'.torusH),
      (b' ≫ emb') ≫ e'.inv ≫ e.hom = (b' ≫ eH'.inv ≫ eH.hom) ≫ emb := by
    intro b'
    have h1 := hℓ' (b' ≫ eH'.inv)
    have h2 := hℓ (b' ≫ eH'.inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h1 h2
    rw [Category.assoc, Category.assoc, Category.assoc, h2, ← Category.assoc b', h1,
      Category.assoc, Iso.hom_inv_id_assoc]
  -- divisibility for the pinned roots of `H` at the twisted cocharacter
  have hk : ∀ j, k ∣ dH.toSplitPinning.rootDatum.toLinearMap
      (dH.toSplitPinning.rootDatum.root j)
      (cocharacterLattice.galoisRepresentation F K c'.torusH σ b ≫ eH'.inv) := by
    refine dvd_pinnedRoot_of_dvd_roots hdata hc' heH' _ (fun χ hχ => ?_)
    rw [← cocharacterLattice.galoisRepresentation_postcompose,
      latticePairing_galoisRepresentation_right]
    exact hroots _ ((mem_roots_galois_iff F K c'.inclusion σ⁻¹ χ).2 hχ)
  -- the `H`-side Galois difference
  set d := cocharacterLattice.galoisRepresentation F K c.torusH σ (b ≫ eH'.inv ≫ eH.hom) -
    cocharacterLattice.galoisRepresentation F K c'.torusH σ b ≫ eH'.inv ≫ eH.hom with hd
  have hxd : k • x = -(d ≫ emb) := by
    rw [hx, hemb', cocharacterLattice.galoisRepresentation_postcompose F K c'.embedding σ b,
      ← hemb', hCI, hCI, hemb, cocharacterLattice.galoisRepresentation_postcompose F K
        c.embedding σ, ← hemb, hd, Preadditive.sub_comp, neg_sub]
  set xH := -(x ≫ inv emb) with hxH
  have hxHemb : xH ≫ emb = -x := by
    rw [hxH, Preadditive.neg_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hkxH : k • xH = d := by
    apply (cancel_mono emb).1
    rw [Preadditive.zsmul_comp, hxHemb, smul_neg, hxd, neg_neg]
  have h := sT_galoisTwist_eq_one hdata hc heH heH' σ b hk0 hk xH hkxH
  rw [← hemb, hxHemb, ofAdd_neg, map_inv, inv_eq_one] at h
  exact h

end Langlands.Endoscopy.TransferFactor
