import Langlands.Endoscopy.Rigid.StableConjugateFactor
import Langlands.Endoscopy.Rigid.StronglyRegularTerms

/-! # The trivial twist in (5.1) under prescribed choice existence -/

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

/-- The unprimed factor of Kaletha (5.1) for the trivial twist is the LS transfer factor, given
existence of admissible choices on each prescribed strongly regular embedding and normalization
at a pair admitting a choice. The same auxiliary data work at all rational geometric conjugates. -/
theorem rigidFactorTrivial_of_prescribedChoices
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
    {γH' : affinePoints XH.G (CommAlgCat.of F F)} {γG' : affinePoints XG.G (CommAlgCat.of F F)}
    (hΔ : IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH' γG')
    {c' : QuasiSplitChoice F K L.untwisted XG.G XH.G}
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    (hchoices : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (iT : T.toGrp ⟶ XG.G)
      (hT : IsMaximalTorus iT) (TH : CommGroupScheme (Spec (CommRingCat.of F)))
      (iH : TH.toGrp ⟶ XH.G) (f : TH ⟶ T) (δH : affinePoints TH.toGrp (CommAlgCat.of F F)),
      IsMaximalTorus iH → IsIso f → IsAdmissibleEmbedding dG dH ℓ iT iH f →
      IsStronglyRegularPoint F K (affinePointsTarget T.toGrp iT (CommAlgCat.of F F)
        (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH)) →
      ∃ (aData : splitCharacters F K T → Kˣ) (chi : splitCharacters F K T → Kˣ → ℂˣ)
        (weilChi : splitCharacters F K T → WF → ℂˣ)
        (sT : Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ)
        (rootDatum : RootPairing (rootFinset K iT) ℤ (splitCharacters F K T)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)))
        (base : rootDatum.Base)
        (rootDatumH : RootPairing (rootFinsetFrom K iT iH f) ℤ (splitCharacters F K T)
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)))
        (baseH : rootDatumH.Base)
        (dualTorus : (Multiplicative (cocharacterLattice
          ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) →* ℂˣ) →* ComplexGL L.n)
        (rootHom : rootFinset K iT → Multiplicative ℂ →* ComplexGL L.n)
        (rootHomH : rootFinsetFrom K iT iH f → Multiplicative ℂ →* ComplexGL L.n),
        IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH
          (affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH)
          (affinePointsTarget T.toGrp iT (CommAlgCat.of F F)
            (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH))
          ⟨T, iT, hT, TH, iH, f, δH, aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH,
            dualTorus, rootHom, rootHomH⟩) :
    IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ := by
  rintro gH δ₀ v₀ ⟨a, b, hterms, rfl⟩
  obtain ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, f, δH, κ, hκσ, hκZ, cl, jbar, sS,
    hδK, hδ₀, hiS, hiH, hf, hadm, -, hδH, hδ, hκ, hκS, hcl, hcomm, hsS, rfl, rfl⟩ := hterms
  subst gH δ
  have hreg := isStronglyRegularPoint_of_centralizer hδK hiS hκ hκS
  obtain ⟨aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH, dualTorus, rootHom,
    rootHomH, hc⟩ := hchoices XS.S iS hiS TH iH f δH hiH hf hadm hreg
  let c : QuasiSplitChoice F K L.untwisted XG.G XH.G :=
    ⟨XS.S, iS, hiS, TH, iH, f, δH, aData, chi, weilChi, sT, rootDatum, base, rootDatumH, baseH,
      dualTorus, rootHom, rootHomH⟩
  exact transferFactor_stableConjugate hinv hiota hsurj hXG hD a₀ hΔ hc' c hc XS.Z XS.Sbar
    XS.z XS.q hXS hδK d δ₀ hδ₀ κ hκσ hκZ hκ hκS cl hcl hf hiH jbar sS hcomm hsS

end Langlands.Endoscopy.Rigid
