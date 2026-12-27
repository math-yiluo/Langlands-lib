import Langlands.Endoscopy.Rigid.DeltaIIIOneReduction
import Langlands.Endoscopy.Rigid.TorusProjection
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization

/-! # The Langlands–Shelstad factor at a stable conjugate and the rigid pairing

For choices `c` of Langlands–Shelstad §3 on a maximal torus `S` with `δ = c.imageInG`, and `δ₀`
stably conjugate to `δ`, a transfer factor `Δ` satisfies `Δ(γ_H, δ₀) = Δ(γ_H, δ) ⟨inv(δ, δ₀), ṡ_S⟩⁻¹`
(Kaletha 2016, §5.3, proof of Proposition 5.6). -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Endoscopy.TransferFactor

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.LocalDuality Multiplicative
open scoped _root_.CategoryTheory.MonObj

section Ratio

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
  {v : AbsoluteValue F ℝ}

/-- For choices `c` admissible at `(γ_H, γ_G)` and at `(γ_H, γ_G₀)`, a transfer factor `Δ`
normalized at a pair with admissible choices satisfies
`Δ(γ_H, γ_G₀) = Δ(γ_H, γ_G) Δ_III₁(γ_H, γ_G₀) / Δ_III₁(γ_H, γ_G)`: of the terms of `Δ_0`
(`deltaZero`), only `Δ_III₁` involves the point of `G`. -/
theorem IsTransferFactorAt.eq_mul_deltaIIIOne
    {Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ}
    {γH' : affinePoints H (CommAlgCat.of F F)} {γG' : affinePoints G (CommAlgCat.of F F)}
    (hΔ : IsTransferFactorAt D q a₀ dsc dG dH ℓ pair art jH s₀ sH v Δ γH' γG')
    {c' : QuasiSplitChoice F K L G H}
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' γG' c')
    {γH : affinePoints H (CommAlgCat.of F F)} {γG γG₀ : affinePoints G (CommAlgCat.of F F)}
    {c : QuasiSplitChoice F K L G H}
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG c)
    (hc₀ : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH γG₀ c) :
    Δ γH γG₀ = Δ γH γG *
      ((deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG₀ c.image c.sT : ℂ) /
        (deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT : ℂ)) := by
  rw [hΔ γH γG₀ c c' hc₀ hc', hΔ γH γG c c' hc hc']
  unfold deltaZero
  have hu : ((deltaIIIOne F K (choiceWithTorus a₀ c.inclusion c.isMaximal) γG c.image c.sT :
    ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp

end Ratio

end Langlands.Endoscopy.TransferFactor

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.LocalDuality Multiplicative
open scoped _root_.CategoryTheory.MonObj
open Langlands.Endoscopy.TransferFactor

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Refinement

variable [IsSepClosure F K]

/-- For a refined endoscopic datum, the hypothesis of
`IsTransportedRefinement.apply_mk_latticeMap` holds when `s_T` is carried to `s` by the dual
torus `jH` (`jH(s_T ∘ (f ∘ e_H)_*) = s`, as for admissible choices, `IsQuasiSplitChoice`): then
`ṡ_S(q_* λ) = s_T(λ)` for every `λ ∈ X_*(S)`. The image of `ṡ` in `Ĥ` is `s`
(`IsRefinedEndoscopicDatum.image`), and `jH` is injective. -/
theorem IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus
    {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
    {D : StandardEndoscopicDatum L} {q : WF →* (K ≃ₐ[F] K)}
    {XG : ReductiveObject F} [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    {dG : GaloisPinningData F K XG.G} {jG : PinnedDualTorus dG →* ComplexGL L.n}
    {xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] {hXH : XH.IsValid K} {dH : GaloisPinningData F K XH.G}
    {jH : PinnedDualTorus dH →* ComplexGL L.n}
    {xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n}
    {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
    {ζ : XG.Z ≅ XH.Z} {s : ReductiveDualPlus hXH}
    (hD : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s)
    {XS : TorusObject F} {jbar : XS.Sbar.toGrp ⟶ XH.Gbar} {sS : TorusDualPlus (K := K) XS}
    (hsS : IsTransportedRefinement hXH s XS jbar sS)
    {TH : CommGroupScheme (Spec (CommRingCat.of F))} {iH : TH.toGrp ⟶ XH.G}
    (hiH : IsMaximalTorus iH) {f : TH ⟶ XS.S} [IsIso f]
    (hcomm : CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q)
    {hH : affinePoints XH.G (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH}
    (hconj : IsConjugatingIso dH iH hH eH)
    {sT : Multiplicative (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj XS.S)) →* ℂˣ}
    (hs : jH (sT.comp (cocharacterTransport dH eH f).toMultiplicative) = D.s)
    (lam : Ylat F K XS.S) :
    sS (ofAdd (YbarPlus.mk (K := K) XS.q (latticeMap XS.q lam))) = sT (ofAdd lam) := by
  obtain ⟨p, hp, hps⟩ := hD.image
  exact hsS.apply_mk_latticeMap hiH hcomm hp hconj (hD.endoscopic.injective (hps.trans hs.symm)) lam

end Refinement

section Factor

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSepClosure F K] [IsGalois F K]

/-- The transfer factor at a stable conjugate (Langlands–Shelstad §3.4, Kaletha 2016 §5.3): let
`c` be choices admissible at `(γ_H, δ)` with `δ = c.imageInG`, on the torus `S = c.torus` of an
object `[Z_S → S]` of `𝒯`, carrying the data of Kaletha's factor (5.1) for the trivial rigid
inner twist at `δ₀ ∈ G(F)`: a stable conjugate `d` of `δ` with point `δ₀`, the bijection
`κ : S(K) → G(K)_δ` given by `c.inclusion`, a class `c_S` mapping to `inv(δ, δ₀)` under `κ`, and
`ṡ_S = ṡ_{γ,δ}` (`IsTransportedRefinement`) for `j̄ : S̄ → H̄` compatible with `c.embedding`. Then
`Δ(γ_H, δ) ⟨c_S, ṡ_S⟩⁻¹ = Δ(γ_H, δ₀)` for a transfer factor `Δ` normalized at a pair with
admissible choices. -/
theorem transferFactor_stableConjugate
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
    {gH : affinePoints XH.G (CommAlgCat.of F F)} (c : QuasiSplitChoice F K L.untwisted XG.G XH.G)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH gH c.imageInG c)
    (Zs : GroupScheme (Spec (CommRingCat.of F))) (Sbar : CommGroupScheme (Spec (CommRingCat.of F)))
    (zs : Zs ⟶ c.torus.toGrp) (qs : c.torus ⟶ Sbar)
    (hXS : (TorusObject.mk Zs c.torus Sbar zs qs).IsValid K)
    {δK : RationalPoint K XG.G} (hδK : δK.val = GaloisPoint.extend F K XG.G c.imageInG)
    (d : StableConjugate (RigidInnerTwist.trivial W XG.G XG.z) δK)
    (δ₀ : affinePoints XG.G (CommAlgCat.of F F)) (hδ₀ : d.point = GaloisPoint.extend F K XG.G δ₀)
    (κ : affinePoints c.torus.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
    (hκσ : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints c.torus.toGrp (CommAlgCat.of F K)),
      κ (σ • x) = σ • κ x)
    (hκZ : ∀ x ∈ pointSubgroup K zs,
      κ x ∈ (pointSubgroup K XG.z).subgroupOf (pointCentralizer δK.val))
    (hκ : Function.Bijective κ)
    (hκS : ∀ x, (κ x : XG.G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget c.torus.toGrp c.inclusion (CommAlgCat.of F K) x)
    (cl : SchemeRigidH1 W zs) (hcl : RigidH1.map W κ hκσ hκZ cl = invariant hXG.central hsurj d)
    (hf : IsIso c.embedding) (hiH : IsMaximalTorus c.inclusionH)
    (jbar : Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) (TorusObject.mk Zs c.torus Sbar zs qs))
    (hcomm : CommGroupScheme.groupHom (c.embedding ≫ qs) ≫ jbar = c.inclusionH ≫ XH.q)
    (hsS : IsTransportedRefinement hXH s (TorusObject.mk Zs c.torus Sbar zs qs) jbar sS) :
    Δ gH c.imageInG *
        (((torusPairing iotaT (TorusObject.mk Zs c.torus Sbar zs qs) hXS cl sS)⁻¹ : ℂˣ) : ℂ) =
      Δ gH δ₀ := by
  have hδK' : δK.val = torusPoints F K (choiceWithTorus a₀ c.inclusion c.isMaximal)
      (GaloisPoint.extend F K c.torus.toGrp c.image) := hδK.trans (extend_imageInG a₀ c)
  have hcent := centralizerLeTorus_of_surjective a₀ c.inclusion c.isMaximal c.image hδK' κ hκ.2 hκS
  have hx : d.conj⁻¹ * GaloisPoint.extend F K XG.G δ₀ * d.conj⁻¹⁻¹ =
      GaloisPoint.extend F K XG.G c.imageInG := by
    rw [← hδ₀, ← d.conj_eq]
    change d.conj⁻¹ * (d.conj * δK.val * d.conj⁻¹) * d.conj⁻¹⁻¹ = _
    rw [← hδK]
    group
  have hc₀ := IsQuasiSplitChoice.of_conj D q a₀ dsc dG dH ℓ pair art jH s₀ sH hc hcent d.conj⁻¹ hx
  have hsT : ∀ lam : Ylat F K c.torus,
      sS (ofAdd (YbarPlus.mk (K := K) qs (latticeMap qs lam))) = c.sT (ofAdd lam) := by
    obtain ⟨hH, eH, hconj, hdual⟩ := hc.dualTorus_eq
    exact fun lam => IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus hD hsS hiH hcomm hconj
      ((hdual c.sT).symm.trans hc.sT) lam
  rw [IsTransferFactorAt.eq_mul_deltaIIIOne hΔ hc' hc hc₀,
    deltaIIIOne_imageInG_eq_one D q a₀ dsc dG dH ℓ pair art jH s₀ sH hc hcent,
    deltaIIIOne_stableConjugate hinv hiota hsurj hXG.central a₀ (TorusObject.mk Zs c.torus Sbar zs qs)
      hXS c.inclusion c.isMaximal c.image hδK' d δ₀ hδ₀ κ hκσ hκZ hκ hκS cl hcl sS c.sT hsT
      hc₀.deltaIIIOne,
    Units.val_one, div_one]

end Factor

end Langlands.Endoscopy.Rigid
