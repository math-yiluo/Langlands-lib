import Langlands.Endoscopy.TransferFactor.SplittingChange
import Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl
import Langlands.GroupScheme.Torus.ProperCocharacters
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.InnerAutomorphism

/-! # Changing `s_T`, the Borel subgroups and the Γ-splittings in `Δ_0` (the reduction)

Langlands–Shelstad, *On the definition of transfer factors* (1987), Theorem 3.7.A, the step
where admissible choices `c` for `(γ_H, γ_G)` (quasi-split `G`) are changed only in `s_T`, the root
data with their bases, the embedding `T̂ → Ĝ` and the simple root homomorphisms of the
Γ-splittings of `ᴸG` and `𝓗`. This module proves
`DeltaZeroSplittingChangeReductionStatement` (`deltaZeroSplittingChangeReduction`) from the
following steps.

* `sT_eq_of_isQuasiSplitChoice`: `s_T` does not change. Both embeddings `T̂ → Ĝ` are `jH`
  composed with transports by conjugating isomorphisms, which differ by an element of the Weyl
  group of `H`, and `s` is trivial on the coroot span.
* `deltaZero_splittingChange_eq_of_deltaIIITwo_eq`: hence `Δ_I`, `Δ_II`, `Δ_III₁` and `Δ_IV` do not
  change, and `Δ_0` changes only through `Δ_III₂`.
* `deltaIIITwo_splittingChange_eq_of_conj`: if the χ-data embeddings `ξ_T` and `ξ_{T_H}` are
  carried to χ-data embeddings for the new Γ-splittings by elements `k`, `kH` of the dual group
  that carry the old `T̂ → Ĝ` to the new one, then `Δ_III₂` does not change. Here `k⁻¹ kH`
  centralizes the torus, so the cocycle `a` of LS §3.5 changes by a coboundary.
* `deltaZeroSplittingChangeReduction`: the transport of χ-data embeddings is
  `DeltaIIITwoEmbeddingTransportStatement` (Langlands–Shelstad (2.6.1) and Lemma 2.6.A for
  admissible choices). With it, `DeltaIIITwoChoiceValueEqStatement` and the first part of
  `DeltaIIITwoChoiceCocycleClassStatement`, the steps above give
  `DeltaZeroSplittingChangeStatement`. The three inputs are hypotheses of the reduction and are
  not proved here.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Conjugating

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  (dH : GaloisPinningData F K H) {TH : CommGroupScheme (Spec (CommRingCat.of F))}
  {iH : TH.toGrp ⟶ H}

omit [LocallyOfFiniteType H.X.hom] in
theorem isNormalizingPoint_of_isConjugatingIso {h h' : affinePoints H (CommAlgCat.of F K)}
    {e e' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH h e) (he' : IsConjugatingIso dH iH h' e') :
    IsNormalizingPoint dH.toSplitPinning.inclusion ((basePoints F K H).symm (h⁻¹ * h'))
      (e' ≪≫ e.symm) := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : Smooth dH.toSplitPinning.torus.toGrp.X.hom := dH.toSplitPinning.isSplitTorus.smooth
  have : IsReduced dH.toSplitPinning.torus.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      dH.toSplitPinning.torus.toGrp.X.hom
  unfold IsNormalizingPoint
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed
      K dH.toSplitPinning.torus.toGrp.X)
  intro t
  have hc : (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).constantPoint
      ((basePoints F K H).symm (h⁻¹ * h')) (Over.mk (𝟙 (Spec (CommRingCat.of K))))) =
      (basePoints F K H).symm (h⁻¹ * h') := by
    unfold constantPoint
    convert Category.id_comp _
    exact Over.OverMorphism.ext rfl
  have h1 := he (t ≫ (CommGroupScheme.groupHom (e' ≪≫ e.symm).hom).hom.hom)
  have h2 := he' t
  change t ≫ (dH.toSplitPinning.inclusion.hom.hom ≫ (GroupScheme.innerIso _ _).hom.hom.hom) =
    t ≫ ((CommGroupScheme.groupHom (e' ≪≫ e.symm).hom).hom.hom ≫
      dH.toSplitPinning.inclusion.hom.hom)
  apply (basePoints F K H).injective
  rw [← Category.assoc t, GroupScheme.comp_innerIso_hom, hc, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply, ← Category.assoc t]
  have h3 : (t ≫ (CommGroupScheme.groupHom (e' ≪≫ e.symm).hom).hom.hom) ≫
      (CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map iH).hom.hom =
      t ≫ (CommGroupScheme.groupHom e'.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map iH).hom.hom := by
    have h4 : CommGroupScheme.groupHom (e' ≪≫ e.symm).hom ≫ CommGroupScheme.groupHom e.hom =
        CommGroupScheme.groupHom e'.hom := by
      change CommGroupScheme.groupHom ((e' ≪≫ e.symm).hom ≫ e.hom) = _
      simp
    rw [← h4]
    rfl
  rw [h3, h2] at h1
  rw [← mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul] at h1
  rw [← h1]
  group

omit [LocallyOfFiniteType H.X.hom] in
theorem sub_mem_corootSpan_of_isConjugatingIso {h h' : affinePoints H (CommAlgCat.of F K)}
    {e e' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (he : IsConjugatingIso dH iH h e) (he' : IsConjugatingIso dH iH h' e')
    (ξ : cocharacterLattice dH.toSplitPinning.torus) :
    ξ ≫ (e' ≪≫ e.symm).hom - ξ ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ :=
  AlgebraicFundamentalGroup.IsNormalizingPoint.sub_mem_corootSpan
    dH.toSplitPinning.isConnectedReductive dH.toSplitPinning.isSplitTorus
    dH.toSplitPinning.isMaximalTorus dH.toSplitPinning.isRootDatum
    (isNormalizingPoint_of_isConjugatingIso dH he he') ξ

omit [IsSepClosure F K] [LocallyOfFiniteType H.X.hom] in
theorem cocharacterTransport_trans {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (e e' : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH)
    (f : TH ⟶ T) (ξ : cocharacterLattice dH.toSplitPinning.torus) :
    cocharacterTransport dH e f (ξ ≫ (e' ≪≫ e.symm).hom) = cocharacterTransport dH e' f ξ := by
  change (ξ ≫ (e' ≪≫ e.symm).hom) ≫ e.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f =
    ξ ≫ e'.hom ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f
  simp

end Conjugating

section Dual

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL) (q : W →* (K ≃ₐ[F] K))
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {dH : GaloisPinningData F K H}

theorem apply_corootSpan_eq_one {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    (hj : IsDualGroupData D.group dH q jH xH) {t : PinnedDualTorus dH} (ht : jH t = D.s)
    (y : cocharacterLattice dH.toSplitPinning.torus)
    (hy : y ∈ dH.toSplitPinning.rootDatum.corootSpan ℤ) : t (Multiplicative.ofAdd y) = 1 := by
  have hy' : y ∈ Submodule.span ℤ (Set.range dH.toSplitPinning.rootDatum.coroot) := hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨u, hu1, hu⟩ :=
      (hj.roots_eq _ (dH.toSplitPinning.rootDatum.ne_zero' i)).2 ⟨i, rfl⟩
    exact apply_eq_one_of_isDualRootHom D jH ht hu hu1
  | zero => simp
  | add x z _ _ hx hz => rw [ofAdd_add, map_mul, hx, hz, one_mul]
  | smul n x _ hx => rw [ofAdd_zsmul, map_zpow, hx, one_zpow]

end Dual

section Conjugacy

variable {W : Type*} [Group W] {Γ : Type*} [Group Γ] (q : W →* Γ)
  {Y : Type*} [AddCommGroup Y] (ρY : Representation ℤ Γ Y)

theorem dualAct_mul (w : W) (t t' : Multiplicative Y →* ℂˣ) :
    dualAct q ρY w (t * t') = dualAct q ρY w t * dualAct q ρY w t' := rfl

theorem dualAct_inv (w : W) (t : Multiplicative Y →* ℂˣ) :
    dualAct q ρY w t⁻¹ = (dualAct q ρY w t)⁻¹ := rfl

theorem dualAct_mul_left (w w' : W) (t : Multiplicative Y →* ℂˣ) :
    dualAct q ρY (w * w') t = dualAct q ρY w (dualAct q ρY w' t) := by
  ext y
  simp only [dualAct, map_mul, mul_inv_rev]
  rfl

omit [Group W] [Group Γ] [AddCommGroup Y] in
private theorem coboundary_aux {M : Type*} [CommGroup M] (A B T : M) :
    B * T⁻¹ = A * T⁻¹ * (B * A⁻¹) := by
  rw [mul_assoc, mul_comm B A⁻¹, mul_left_comm T⁻¹ A⁻¹, mul_inv_cancel_left, mul_comm]

/-- A coboundary `w ↦ (w t) t⁻¹` is a 1-cocycle of `W` in `T̂`. -/
theorem isDualCocycle_coboundary (t : Multiplicative Y →* ℂˣ) :
    IsDualCocycle q ρY (fun w => dualAct q ρY w t * t⁻¹) := by
  intro w w'
  simp only [dualAct_mul, dualAct_inv, dualAct_mul_left]
  exact coboundary_aux (M := Multiplicative Y →* ℂˣ) _ _ _

variable {X : Type*} [AddCommGroup X] (ρX : Representation ℤ Γ X) {I : Type*} [Fintype I]
  {n : ℕ}

/-- The matrix part `c(w)` of a χ-data embedding acts on the torus `j(T̂)` by the transport of the
action of `w`. -/
theorem IsChiEmbedding.conj_torus {grp : Subgroup (ComplexGL n × W)} {P : RootPairing I ℤ X Y}
    {b : P.Base} {χ : X → W → ℂˣ} {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n}
    {x : I → Multiplicative ℂ →* ComplexGL n} {s₀ c : W → ComplexGL n}
    (h : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c) (w : W) (t : Multiplicative Y →* ℂˣ) :
    c w * j t * (c w)⁻¹ = j (dualAct q ρY w t) := by
  obtain ⟨-, Λ, S, v₀, v₁, -, h⟩ := h
  obtain ⟨ω, m, ⟨-, hm⟩, hc⟩ := h w
  rw [hc]
  set r := chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁ w
  have hm' := hm t
  calc j r * m * s₀ w * j t * (j r * m * s₀ w)⁻¹
      = j r * (m * (s₀ w * j t * (s₀ w)⁻¹) * m⁻¹) * (j r)⁻¹ := by group
    _ = j r * j (dualAct q ρY w t) * (j r)⁻¹ := by rw [hm']; rfl
    _ = j (dualAct q ρY w t) := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm r, mul_assoc, mul_inv_cancel, mul_one]

variable [TopologicalSpace W] {L : TwistedMatrixLGroup W} {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL)
  {IH : Type*} [Fintype IH]

/-- Langlands–Shelstad (2.6.1), (2.6.2) at the level of the cocycle `a` of §3.5: if the χ-data
embeddings `ξ_T` (matrix part `cG`) and `ξ_{T_H}` (matrix part `cH`) are carried to new ones
`cG'`, `cH'` by fixed elements `k`, `kH` of the dual group that carry `j` to the same `j'`, then
the new embeddings define the cocycle `a` times a coboundary. -/
theorem exists_isDeltaIIITwoCocycle_of_conj
    {P P' : RootPairing I ℤ X Y} {b : P.Base} {b' : P'.Base} {PH' : RootPairing IH ℤ X Y}
    {bH' : PH'.Base} {χ : X → W → ℂˣ} {j j' : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n}
    {x x' : I → Multiplicative ℂ →* ComplexGL L.n} {xH' : IH → Multiplicative ℂ →* ComplexGL L.n}
    {s₀ sH : W → ComplexGL L.n} {a : W → Multiplicative Y →* ℂˣ}
    {cG cH cG' cH' : W → ComplexGL L.n} {k kH : ComplexGL L.n}
    (hsplit : IsDualSplitting L.group P b j x s₀)
    (hsplit' : IsDualSplitting L.group P' b' j' x' s₀)
    (hsplitH' : IsDualSplitting D.group PH' bH' j' xH' sH)
    (hG : IsChiEmbedding L.group P b ρX ρY q χ j x s₀ cG)
    (hG' : IsChiEmbedding L.group P' b' ρX ρY q χ j' x' s₀ cG')
    (hH' : IsChiEmbedding D.group PH' bH' ρX ρY q χ j' xH' sH cH')
    (ha : ∀ w, cH w = j (a w) * cG w)
    (hk : ((k, 1) : ComplexGL L.n × W) ∈ L.group) (hkH : ((kH, 1) : ComplexGL L.n × W) ∈ L.group)
    (hj : ∀ t, j' t = k * j t * k⁻¹) (hjH : ∀ t, j' t = kH * j t * kH⁻¹)
    (hcG : ∀ w, cG' w = k * cG w * k⁻¹) (hcH : ∀ w, cH' w = kH * cH w * kH⁻¹) :
    ∃ t, IsDeltaIIITwoCocycle D P' b' PH' bH' ρX ρY q χ j' x' xH' s₀ sH
      (fun w => a w * (dualAct q ρY w t * t⁻¹)) := by
  have hmem : ((k⁻¹ * kH, 1) : ComplexGL L.n × W) ∈ L.group := by
    have := L.group.mul_mem (L.group.inv_mem hk) hkH
    simpa using this
  obtain ⟨t₀, ht₀⟩ := hsplit.centralizer_le _ hmem fun t => by
    have h1 := (hj t).symm.trans (hjH t)
    calc k⁻¹ * kH * j t = k⁻¹ * (kH * j t * kH⁻¹) * kH := by group
      _ = k⁻¹ * (k * j t * k⁻¹) * kH := by rw [h1]
      _ = j t * (k⁻¹ * kH) := by group
  have hkH' : kH = k * j t₀ := by rw [ht₀]; group
  refine ⟨t₀⁻¹, hsplit', hsplitH', cG', cH', hG', hH', fun w => ?_⟩
  have hconj := IsChiEmbedding.conj_torus q ρY ρX hG w t₀⁻¹
  have hii : t₀⁻¹⁻¹ = t₀ := inv_inv t₀
  have hinv : j t₀⁻¹ = (j t₀)⁻¹ := map_inv j t₀
  have e1 : j (a w * (dualAct q ρY w t₀⁻¹ * t₀⁻¹⁻¹)) =
      j t₀ * j (a w) * j (dualAct q ρY w t₀⁻¹) := by
    rw [hii, ← map_mul, ← map_mul, mul_comm (dualAct q ρY w t₀⁻¹) t₀, ← mul_assoc,
      mul_comm (a w) t₀]
  rw [hcH, hcG, hj, ha, hkH', e1, ← hconj, hinv]
  group

end Conjugacy

section Choice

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

theorem sT_eq_of_isQuasiSplitChoice
    (hdata : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {base : rootDatum.Base}
    {rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {baseH : rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH }) :
    sT = c.sT := by
  obtain ⟨hH, eH, hconj, hdual⟩ := hc.dualTorus_eq
  obtain ⟨hH', eH', hconj', hdual'⟩ := hc'.dualTorus_eq
  obtain ⟨xH, hL⟩ := hdata.dualH
  obtain ⟨v, -, -, -, -, cc, ⟨hsplit, -⟩, -⟩ := hc.deltaIIITwo
  have hsbar : jH (sT.comp (cocharacterTransport dH eH' c.embedding).toMultiplicative) = D.s :=
    (hdual' sT).symm.trans hc'.sT
  have hker := apply_corootSpan_eq_one D q hL.1 hsbar
  have hξ : ∀ ξ : cocharacterLattice dH.toSplitPinning.torus,
      sT (Multiplicative.ofAdd (cocharacterTransport dH eH c.embedding ξ)) =
        sT (Multiplicative.ofAdd (cocharacterTransport dH eH' c.embedding ξ)) := by
    intro ξ
    have hm := sub_mem_corootSpan_of_isConjugatingIso dH hconj' hconj ξ
    rw [← cocharacterTransport_trans dH eH' eH c.embedding ξ]
    have h1 := hker _ hm
    rw [← sub_add_cancel (ξ ≫ (eH ≪≫ eH'.symm).hom) ξ, map_add, ofAdd_add, map_mul]
    rw [show sT (Multiplicative.ofAdd (cocharacterTransport dH eH' c.embedding
      (ξ ≫ (eH ≪≫ eH'.symm).hom - ξ))) = 1 from h1, one_mul]
  have key : c.dualTorus sT = c.dualTorus c.sT := by
    rw [hc.sT, hdual sT, ← hsbar]
    congr 1
    exact MonoidHom.ext fun ξ => hξ (Multiplicative.toAdd ξ)
  exact hsplit.injective key

/-- For a change of `s_T`, of the root data with their bases, of `T̂ → Ĝ` and of the root
homomorphisms between admissible choices, `Δ_I`, `Δ_II`, `Δ_III₁` and `Δ_IV` are unchanged, so
`Δ_0` is unchanged as soon as `Δ_III₂` is. -/
theorem deltaZero_splittingChange_eq_of_deltaIIITwo_eq (v : AbsoluteValue F ℝ)
    (hdata : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {base : rootDatum.Base}
    {rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {baseH : rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH })
    (h3 : deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      deltaIIITwo D rootDatum base rootDatumH baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi dualTorus rootHom rootHomH s₀ sH) :
    deltaZero D q a₀ dsc pair s₀ sH v γG c =
      deltaZero D q a₀ dsc pair s₀ sH v γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH } := by
  have hs := sT_eq_of_isQuasiSplitChoice hdata hc hc'
  subst hs
  unfold deltaZero
  rw [h3]
  rfl

/-- The cancellation step for `Δ_III₂` (Langlands–Shelstad (2.6.1), (2.6.2) and §3.5): if the
χ-data embeddings `ξ_T`, `ξ_{T_H}` of admissible choices `c` (matrix parts `cG`, `cH`, cocycle `a`)
are carried to χ-data embeddings for the changed Γ-splittings by fixed elements `k`, `kH` of the
dual group that carry `T̂ → Ĝ` of `c` to the new one, then `Δ_III₂` is unchanged. Uses the
uniqueness of the value of `Δ_III₂` and the cocycle property of `a`. -/
theorem deltaIIITwo_splittingChange_eq_of_conj
    (hval : DeltaIIITwoChoiceValueEqStatement.{u})
    (hdata : IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {rootDatum : RootPairing (rootFinset K c.inclusion) ℤ (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {base : rootDatum.Base}
    {rootDatumH : RootPairing (rootFinsetFrom K c.inclusion c.inclusionH c.embedding) ℤ
        (splitCharacters F K c.torus)
        (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus))}
    {baseH : rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
          ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
        Multiplicative ℂ →* ComplexGL L.n}
    (hsr : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
        { c with
          sT := sT, rootDatum := rootDatum, base := base, rootDatumH := rootDatumH,
          baseH := baseH, dualTorus := dualTorus, rootHom := rootHom, rootHomH := rootHomH })
    {a : W → Multiplicative (cocharacterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {cG cH cG' cH' : W → ComplexGL L.n} {k kH : ComplexGL L.n}
    (hG : IsChiEmbedding L.group c.rootDatum c.base
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus c.rootHom s₀ cG)
    (hH : IsChiEmbedding D.group c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus c.rootHomH sH
      cH)
    (hG' : IsChiEmbedding L.group rootDatum base
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi dualTorus rootHom s₀ cG')
    (hH' : IsChiEmbedding D.group rootDatumH baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi dualTorus rootHomH sH cH')
    (ha : ∀ w, cH w = c.dualTorus (a w) * cG w)
    (hacoc : IsDualCocycle q (cocharacterLattice.galoisRepresentation F K c.torus) a)
    (hk : ((k, 1) : ComplexGL L.n × W) ∈ L.group) (hkH : ((kH, 1) : ComplexGL L.n × W) ∈ L.group)
    (hj : ∀ t, dualTorus t = k * c.dualTorus t * k⁻¹)
    (hjH : ∀ t, dualTorus t = kH * c.dualTorus t * kH⁻¹)
    (hcG : ∀ w, cG' w = k * cG w * k⁻¹) (hcH : ∀ w, cH' w = kH * cH w * kH⁻¹) :
    deltaIIITwo D c.rootDatum c.base c.rootDatumH c.baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi c.dualTorus c.rootHom c.rootHomH s₀ sH =
      deltaIIITwo D rootDatum base rootDatumH baseH
        (characterLattice.galoisRepresentation F K c.torus)
        (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
        (Abelianization.of c.image) c.weilChi dualTorus rootHom rootHomH s₀ sH := by
  obtain ⟨-, hgal, hgalH, hsub, hpair, -, ⟨hsplit, hsplitH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨-, hgal', hgalH', hsub', hpair', -, ⟨hsplit', hsplitH', -⟩, -⟩ := hc'.deltaIIITwo
  have hcoc : IsDeltaIIITwoCocycle D c.rootDatum c.base c.rootDatumH c.baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q c.weilChi c.dualTorus
      c.rootHom c.rootHomH s₀ sH a := ⟨hsplit, hsplitH, cG, cH, hG, hH, ha⟩
  obtain ⟨t, hcoc'⟩ := exists_isDeltaIIITwoCocycle_of_conj q
    (cocharacterLattice.galoisRepresentation F K c.torus)
    (characterLattice.galoisRepresentation F K c.torus) D hsplit hsplit' hsplitH' hG hG' hH' ha
    hk hkH hj hjH hcG hcH
  have h1 := hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hsr hc _
    ⟨hgal, hgalH, hsub, hpair, a, hcoc, rfl⟩
  have h2 : deltaIIITwo D rootDatum base rootDatumH baseH
      (characterLattice.galoisRepresentation F K c.torus)
      (cocharacterLattice.galoisRepresentation F K c.torus) q (pair c.torus)
      (Abelianization.of c.image) c.weilChi dualTorus rootHom rootHomH s₀ sH =
      pair c.torus (fun w => a w * (dualAct q
        (cocharacterLattice.galoisRepresentation F K c.torus) w t * t⁻¹))
        (Abelianization.of c.image) :=
    hval F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG _ hsr hc' _
      ⟨hgal', hgalH', hsub', hpair', _, hcoc', rfl⟩
  rw [h1, h2]
  change _ = pair c.torus (a * fun w => dualAct q
    (cocharacterLattice.galoisRepresentation F K c.torus) w t * t⁻¹) _
  rw [hpair.map_mul _ _ hacoc (isDualCocycle_coboundary q _ t), MonoidHom.mul_apply,
    hpair.coboundary t, MonoidHom.one_apply, mul_one]

end Choice

/-- `DeltaZeroSplittingChangeReductionStatement`: Langlands–Shelstad Theorem 3.7.A, splitting
step, quasi-split `G`, from the uniqueness of the value of `Δ_III₂` at admissible choices, the
cocycle property of `a` (first part of `DeltaIIITwoChoiceCocycleClassStatement`) and the
transport (2.6.1), (2.6.2) of χ-data embeddings under the change of Γ-splittings. -/
theorem deltaZeroSplittingChangeReduction : DeltaZeroSplittingChangeReductionStatement.{u} := by
  intro hval hcls htrans F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH v hdata γH γG c sT rootDatum base rootDatumH baseH dualTorus rootHom rootHomH hsr hc
    hc'
  obtain ⟨-, -, -, -, -, a, ⟨hsplit, hsplitH, cG, cH, hG, hH, ha⟩, -⟩ := hc.deltaIIITwo
  have hacoc := (hcls F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c hsr
    hc).1 a ⟨hsplit, hsplitH, cG, cH, hG, hH, ha⟩
  obtain ⟨hTG, hTH⟩ := htrans F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c
    sT rootDatum base rootDatumH baseH dualTorus rootHom rootHomH hc hc'
  obtain ⟨k, cG', hk, hj, hG', hcG⟩ := hTG cG hG
  obtain ⟨kH, cH', hkH, hjH, hH', hcH⟩ := hTH cH hH
  exact deltaZero_splittingChange_eq_of_deltaIIITwo_eq v hdata hc hc'
    (deltaIIITwo_splittingChange_eq_of_conj hval hdata hsr hc hc' hG hH hG' hH' ha hacoc hk
      (D.le hkH) hj hjH hcG hcH)

end Langlands.Endoscopy.TransferFactor
