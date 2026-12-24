import Langlands.Endoscopy.TransferFactor.ChiEmbeddingMultiplicativeProof
import Langlands.Endoscopy.TransferFactor.WeilDualTorusConjugacy
import Langlands.Endoscopy.TransferFactor.WeilSplittingTransportRealization
import Langlands.Endoscopy.TransferFactor.WeilCoherenceTits
import Langlands.Endoscopy.TransferFactor.DualTitsTwist
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.Endoscopy.Cover.CanonicalEmbeddingPinningChange

/-! # Twist data and pinning transports for two admissible choices

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), (2.6.1),
(2.6.2), in the matrix model of the Library.

* `IsGaloisRootPairing.autHom` from `ChiEmbeddingMultiplicativeProof` gives the action
  `δ : Γ → Aut(P)` of a Galois-stable root pairing. It acts by `ρX(σ)` on characters
  and `ρY(σ⁻¹)` on cocharacters.
* `twistData_of_isChiEmbedding`: a pinned splitting with unique simple Tits elements that carries a
  χ-data embedding (`IsChiEmbedding`) carries twist data (`DualTits.TwistData`).
* `Weil.exists_twistData_pinningTransport`: for the fixed data of `Weil.IsQuasiSplitTransferData`
  and four explicit hypotheses (`DeltaIIITwoChoiceTitsStatement`,
  `Cover.PinnedDualGroup.SplittingConjugacyStatement`,
  `Cover.PinnedDualGroup.SimpleTitsExistsStatement`,
  `Weil.RegularChoiceSplittingRealizationStatement`),
  the conclusion of `Weil.SplittingChangeTransportStatement`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

namespace Langlands.Endoscopy.TransferFactor

universe u

section Twist

open DualTits

variable {W : Type*} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y} [Fintype ι]
  [P.IsReduced] {b : P.Base} {Γ : Type*} [Group Γ] {ρX : Representation ℤ Γ X}
  {ρY : Representation ℤ Γ Y} {δ : Γ →* RootPairing.Aut P} {q : W →* Γ}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  {s : W → ComplexGL n}

/-- The Galois–Weyl twist of a χ-data embedding makes a pinned splitting with unique simple Tits
elements into twist data. -/
theorem twistData_of_isChiEmbedding {χ : X → W → ℂˣ} {c : W → ComplexGL n}
    (hS : IsDualSplitting grp P b j x s) (hl : SimpleLifts grp b j x)
    (hδ : ∀ σ, (δ σ).toHom.coweightMap = ρY σ⁻¹)
    (hχ : IsChiEmbedding grp P b ρX ρY q χ j x s c) :
    TwistData grp P b ρY δ q j x s := by
  refine ⟨hS, hl, hδ, fun w => ?_⟩
  obtain ⟨-, Λ, S, v₀, v₁, -, h⟩ := hχ
  obtain ⟨ω, m, ⟨hmT, hmc⟩, -⟩ := h w
  have hm := eq_tits hl hmT
  subst hm
  refine ⟨ω, fun t => ?_⟩
  have key := tits_conj hl ω
    (weylDual P ω⁻¹ (t.comp (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative))
  rw [← weylDual_mul, mul_inv_cancel, weylDual_one, ← hmc t] at key
  exact (mul_left_cancel (mul_right_cancel key)).symm

end Twist

namespace Weil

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

theorem exists_twistData_pinningTransport
    (hT : DeltaIIITwoChoiceTitsStatement.{u})
    (hS : Cover.PinnedDualGroup.SplittingConjugacyStatement.{u, u, u})
    (hE : Cover.PinnedDualGroup.SimpleTitsExistsStatement.{u, u, u})
    (hR : RegularChoiceSplittingRealizationStatement.{u})
    (hD : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    {γH : affinePoints H (CommAlgCat.of F F)} {γG : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    {sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ}
    {base : c.rootDatum.Base} {baseH : c.rootDatumH.Base}
    {dualTorus : (Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus)) →* ℂˣ) →*
        ComplexGL L.n}
    {rootHom : rootFinset K c.inclusion → Multiplicative ℂ →* ComplexGL L.n}
    {rootHomH : rootFinsetFrom K c.inclusion c.inclusionH c.embedding →
      Multiplicative ℂ →* ComplexGL L.n}
    (hreg : IsStronglyRegularPoint F K γG)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG
      { c with
        sT := sT, base := base, baseH := baseH, dualTorus := dualTorus, rootHom := rootHom,
        rootHomH := rootHomH }) :
    (∃ (_ : c.rootDatum.IsReduced) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut c.rootDatum)
        (g : ComplexGL L.n) (ω : c.rootDatum.weylGroup),
      DualTits.TwistData L.group c.rootDatum c.base
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q c.dualTorus c.rootHom s₀ ∧
        DualTits.TwistData L.group c.rootDatum base
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q dualTorus rootHom s₀ ∧
        Cover.CanonicalEmbedding.IsPinningTransport L.group c.rootDatum c.base base
          c.dualTorus dualTorus c.rootHom rootHom g ω ∧
        ∀ w, s₀ w = g * s₀ w * g⁻¹) ∧
    ∃ (_ : c.rootDatumH.IsReduced) (δ : (K ≃ₐ[F] K) →* RootPairing.Aut c.rootDatumH)
        (g : ComplexGL L.n) (ω : c.rootDatumH.weylGroup),
      DualTits.TwistData D.group c.rootDatumH c.baseH
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q c.dualTorus c.rootHomH sH ∧
        DualTits.TwistData D.group c.rootDatumH baseH
          (cocharacterLattice.galoisRepresentation F K c.torus) δ q dualTorus rootHomH sH ∧
        Cover.CanonicalEmbedding.IsPinningTransport D.group c.rootDatumH c.baseH baseH
          c.dualTorus dualTorus c.rootHomH rootHomH g ω ∧
        ∀ w, sH w = g * sH w * g⁻¹ := by
  obtain ⟨v, hP, hPH, -, -, cc, ⟨hsG, hsH, cG, cH, hχG, hχH, -⟩, -⟩ := hc.deltaIIITwo
  obtain ⟨v', -, -, -, -, cc', ⟨hsG', hsH', cG', cH', hχG', hχH', -⟩, -⟩ := hc'.deltaIIITwo
  obtain ⟨⟨hred, hlG, -⟩, hredH, hlH, -⟩ :=
    hT F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG c hreg hc
  obtain ⟨⟨-, hlG', -⟩, -, hlH', -⟩ :=
    hT F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG _ hreg hc'
  obtain ⟨⟨Dc, hWc, hjc, hxc⟩, hHc⟩ :=
    hR F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG c hreg hc
  obtain ⟨⟨Dc', hWc', hjc', hxc'⟩, hHc'⟩ :=
    hR F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hD γH γG _ hreg hc'
  obtain ⟨g₀, hg₀, hg₀t⟩ := exists_conj_dualTorus_of_isQuasiSplitChoice hE hD hc hc'
  obtain ⟨-, hH, -⟩ := hD.dualH
  refine ⟨⟨hred, hP.autHom, ?_⟩, ⟨hredH, hPH.autHom, ?_⟩⟩
  · obtain ⟨g, ω, φ, hgs, htr⟩ := hS F K c.torus _ c.rootDatum c.base base W
      { q with continuous_toFun := hD.continuous } L.toMatrixLGroup Dc Dc' s₀ hWc hWc'
      ⟨⟨g₀, D.le hg₀⟩, 1, fun t => by rw [hjc', hjc]; exact hg₀t t⟩
    refine ⟨g.val, ω, twistData_of_isChiEmbedding hsG hlG hP.autHom_coweightMap hχG,
      twistData_of_isChiEmbedding hsG' hlG' hP.autHom_coweightMap hχG', ?_, fun w => ?_⟩
    · refine ⟨g.property, fun a => htr.mem_base_iff a, fun t => ?_, fun a ha z => ?_⟩
      · have e := htr.torusEmbedding_eq t
        rw [hjc', hjc] at e
        exact e
      · have e := htr.rootEmbedding_eq ha z
        rw [hxc' a ha, hxc _ ((htr.mem_base_iff a).mp ha)] at e
        exact e
    · rw [← hgs w, mul_inv_cancel_right]
  · obtain ⟨DcH, hWcH, hjcH, hxcH⟩ := hHc hH
    obtain ⟨DcH', hWcH', hjcH', hxcH'⟩ := hHc' hH
    obtain ⟨g, ω, φ, hgs, htr⟩ := hS F K c.torus _ c.rootDatumH c.baseH baseH W
      { q with continuous_toFun := hD.continuous } ⟨L.n, D.group, hH⟩ DcH DcH' sH hWcH hWcH'
      ⟨⟨g₀, hg₀⟩, 1, fun t => by rw [hjcH', hjcH]; exact hg₀t t⟩
    refine ⟨g.val, ω, twistData_of_isChiEmbedding hsH hlH hPH.autHom_coweightMap hχH,
      twistData_of_isChiEmbedding hsH' hlH' hPH.autHom_coweightMap hχH', ?_, fun w => ?_⟩
    · refine ⟨g.property, fun a => htr.mem_base_iff a, fun t => ?_, fun a ha z => ?_⟩
      · have e := htr.torusEmbedding_eq t
        rw [hjcH', hjcH] at e
        exact e
      · have e := htr.rootEmbedding_eq ha z
        rw [hxcH' a ha, hxcH _ ((htr.mem_base_iff a).mp ha)] at e
        exact e
    · rw [← hgs w, mul_inv_cancel_right]

end Choice

end Weil

end Langlands.Endoscopy.TransferFactor
