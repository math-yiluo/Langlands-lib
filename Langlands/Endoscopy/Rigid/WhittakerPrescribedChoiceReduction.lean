import Langlands.Endoscopy.Rigid.StableConjugateFactor
import Langlands.Endoscopy.Rigid.StronglyRegularTerms
import Langlands.Endoscopy.TransferFactor.StronglyRegularConjugate
import Langlands.Endoscopy.TransferFactor.ChoiceConjugateProof

/-! # The unprimed comparison for a factor normalized on strongly regular pairs -/

noncomputable section

universe u

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.LocalDuality Multiplicative
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSepClosure F K] [IsGalois F K]

/-- The unprimed comparison for any scalar multiple of the absolute LS product on strongly
regular pairs admitting choices. The initial existence of prescribed choices is assumed. -/
theorem rigidFactorTrivial_of_isWhittakerNormalized
    (hex : Weil.QuasiSplitChoiceExistsStatement.{u})
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : ∀ y, inv y = GaloisCohomology.Local.invariant F K y)
    {W : UExtension F K} {iotaT : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iotaT)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
    {D : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) {dG : GaloisPinningData F K XG.G}
    {jG : PinnedDualTorus dG →* ComplexGL L.n}
    {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH}
    (hD : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s)
    (a₀ : AlgebraicFundamentalGroup.Choice F XG.G) [IsAffineHom a₀.cover.X.hom]
    [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
    {pair : TorusPairingFamily F K WF} {art : Subgroup WF → WF → Kˣ}
    {s₀ sH : WF → ComplexGL L.n} {v : AbsoluteValue F ℝ}
    {Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ}
    (ε : ℂ) (hΔ : IsWhittakerNormalized D q a₀ dsc dG dH ℓ pair art jH s₀ sH v ε Δ)
    (hd : Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hart : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ XG.G),
      IsMaximalTorus iT → Weil.IsRootArtinFamily q art iT) :
    IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ := by
  rintro gH δ₀ v₀ ⟨a, b, hterms, rfl⟩
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, cl, jbar, sS,
    hδK, hδ₀, hiS, hiH, hf, hadm, -, hδH, hδ, hκ, hκS, hcl, hcomm, hsS, rfl, rfl⟩ := hterms
  subst δ
  have hreg := isStronglyRegularPoint_of_centralizer hδK hiS hκ hκS
  obtain ⟨p, _, hp⟩ := hD.image
  obtain ⟨aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
    rootHomH, hc⟩ := hex F K WF L.untwisted _ D q XG.G XH.G a₀ dsc dG dH ℓ pair art jH s₀ sH hd
      ⟨pinnedCenter p (centerImage s), hp⟩ XS.S iS hiS TH iH f δH (hart XS.S iS hiS) hiH hf hadm hreg
  let c : QuasiSplitChoice F K L.untwisted XG.G XH.G :=
    ⟨XS.S, iS, hiS, TH, iH, f, δH, aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH,
      dualTorus, rootHom, rootHomH⟩
  rw [hδH] at hc
  change IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH gH c.imageInG c at hc
  change IsStronglyRegularPoint F K c.imageInG at hreg
  change δK.val = GaloisPoint.extend F K XG.G c.imageInG at hδK
  have hconj : d.conj * GaloisPoint.extend F K XG.G c.imageInG * d.conj⁻¹ =
      GaloisPoint.extend F K XG.G δ₀ := by
    rw [← hδK]
    exact d.conj_eq.trans hδ₀
  have : Smooth XG.G.X.hom := hd.reductive.smooth
  have hreg₀ := hreg.of_conj d.conj hconj
  have hδK' := hδK.trans (extend_imageInG a₀ c)
  have hcent := centralizerLeTorus_of_surjective a₀ c.inclusion c.isMaximal c.image hδK' κ hκ.2 hκS
  have hx : d.conj⁻¹ * GaloisPoint.extend F K XG.G δ₀ * d.conj⁻¹⁻¹ =
      GaloisPoint.extend F K XG.G c.imageInG := by
    rw [← hconj]
    group
  have hc₀ := Weil.quasiSplitChoiceConjugate F K WF L.untwisted _ D q XG.G XH.G a₀ dsc dG dH ℓ
    pair art jH s₀ sH hd gH c hreg hc δ₀ d.conj⁻¹ hx
  have hsT : ∀ lam : Ylat F K XS.S,
      sS (ofAdd (YbarPlus.mk (K := K) XS.q (latticeMap XS.q lam))) = c.sT (ofAdd lam) := by
    obtain ⟨hH, eH, he, hdual⟩ := hc.dualTorus_eq
    exact fun lam => IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus hD hsS hiH hcomm he
      ((hdual c.sT).symm.trans hc.sT) lam
  change Δ gH c.imageInG * _ = Δ gH δ₀
  rw [hΔ gH c.imageInG c hreg hc, hΔ gH δ₀ c hreg₀ hc₀]
  unfold deltaZero
  rw [deltaIIIOne_imageInG_eq_one D q a₀ dsc dG dH ℓ pair art jH s₀ sH hc hcent,
    deltaIIIOne_stableConjugate hinv hiota hsurj hXG.central a₀ XS hXS c.inclusion c.isMaximal
      c.image hδK' d δ₀ hδ₀ κ hκσ hκZ hκ hκS cl hcl sS c.sT hsT hc₀.deltaIIIOne,
    Units.val_one]
  ring

end Langlands.Endoscopy.Rigid
