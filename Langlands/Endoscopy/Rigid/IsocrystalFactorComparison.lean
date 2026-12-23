import Langlands.Endoscopy.Rigid.IsocrystalFactorStatement
import Langlands.Endoscopy.Rigid.IsocrystalTorusStatement
import Langlands.Endoscopy.Rigid.IsocrystalFactorCocycle
import Langlands.Endoscopy.Rigid.IsocrystalFactorLattice
import Langlands.Endoscopy.Rigid.KottwitzTorusProof
import Langlands.Endoscopy.Rigid.TorusComparisonProof
import Langlands.Endoscopy.Rigid.TorusUniquenessAlgebra

/-! # The comparison of normalized transfer factors from Kottwitz's isomorphism and
Proposition 3.2 ("vs isocrystals", §4.2)

The comparison `IsocrystalFactorComparisonStatement` follows from Kottwitz's isomorphism
`KottwitzTorusStatement` and from Proposition 3.2 of "vs isocrystals"
(`TorusComparisonStatement`). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- If the image of `c ∈ H¹(u → W, Z_S → S)` in `H¹(u → W, S → S)` is the image under the
comparison map (3.14) of the class of a basic cocycle `z_S`, then `z_S ∘ f` takes values in
`Z_S` on `u`: cohomologous cocycles of a commutative group agree on `u`. -/
theorem comparisonCocycle_incl_mem {W : UExtension F K} {E : DExtension F K}
    {f : W.carrier →* E.carrier} (hf : IsPushoutMap W E f)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {ZS : GroupScheme (Spec (CommRingCat.of F))}
    {zs : ZS ⟶ S.toGrp} (c : SchemeRigidH1 W zs) (zS : {z // IsBasicCocycle E (𝟙 S.toGrp) z})
    (h : schemeMap W zs (𝟙 S.toGrp) (𝟙 S.toGrp) zs (by simp) c =
      comparisonMap hf (𝟙 S.toGrp) (BasicH1.mk E (𝟙 S.toGrp) zS))
    (x : U F K) : zS.val.val (f (W.incl x)) ∈ pointSubgroup K zs := by
  induction c using Quotient.inductionOn with
  | h r =>
  have h' : Quotient.mk (rigidSetoid W _ _) _ =
      Quotient.mk (rigidSetoid W _ _) (comparisonCocycle hf (𝟙 S.toGrp) zS) := h
  obtain ⟨a, ha⟩ := Quotient.exact h'
  have hx := ha (W.incl x)
  rw [W.smul_def, W.proj_incl, one_smul, mul_comm a⁻¹, inv_mul_cancel_right] at hx
  change zS.val.val (f (W.incl x)) = _ at hx
  rw [hx]
  exact restrictCocycle_mem W _ x

/-- The comparison of normalized transfer factors of "vs isocrystals", §4.2, from Kottwitz's
isomorphism (`KottwitzTorusStatement`) and Proposition 3.2 (`TorusComparisonStatement`). The data
of a value of the rigid factor (5.10) give the data of a value of the factor (4.1) with
`g = d.conj`, the same tori, `z_S = κ⁻¹(g⁻¹ x_iso σ(g))`, `j_S = f⁻¹ ≫ i_H` and `y` with
`kappa_S(y) = [z_S]`. The pairings agree: by Proposition 3.2 the class `c` is `ι(ȳ)` with
`ȳ = q_*(y - N^⋄(y))`, and (4.7) relates `ṡ(p̄(ȳ))` to `s(p(y))`. -/
theorem isocrystalFactorComparison_of (hK : KottwitzTorusStatement.{u})
    (hT : TorusComparisonStatement.{u}) : IsocrystalFactorComparisonStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ W _ iotaT hiota E hE f hf kappa hkappa hsurj WF _ _ L D q XG _ _ hXG
    dG jG xG XH _ _ _ hXH dH jH xH ℓ ζ sdot hRef C cG cH hCenter _ hcan hcH s _ hImage t x hxt hx
    Δ gH δ' v hv
  obtain ⟨a, b, ⟨δ, δK, d, XS, hXS, ζS, iS, TH, iH, fT, δH, κ, hκσ, hκZ, c, jbar, sS, h1, h2,
    hiS, hiH, hfT, hadm, hzs, h8, h9, hκ, hκi, hc, hq, ⟨pbar, hpbar, hsS⟩, ha, hb⟩, rfl⟩ := hv
  have := hfT
  have hcG : IsCentral cG := hCenter.isCentral
  obtain ⟨cS, hcS⟩ := hcG.exists_factor_maximalTorus hXG.reductive iS hiS
  obtain ⟨zS, hzS, ⟨N', lam, hlam⟩, hzc⟩ := extendedTorusCocycle_exists hf hXG.central hsurj hcG
    t x hxt hx d XS.z iS cS hcS κ hκ hκσ hκZ hκi c hc
  -- the maximal torus `j_S = f⁻¹ ≫ i_H` of `H`
  let e : XS.S.toGrp ≅ TH.toGrp :=
    { hom := CommGroupScheme.groupHom (inv fT)
      inv := CommGroupScheme.groupHom fT
      hom_inv_id := by
        change CommGroupScheme.groupHom (inv fT ≫ fT) = CommGroupScheme.groupHom (𝟙 _)
        rw [IsIso.inv_hom_id]
      inv_hom_id := by
        change CommGroupScheme.groupHom (fT ≫ inv fT) = CommGroupScheme.groupHom (𝟙 _)
        rw [IsIso.hom_inv_id] }
  have hj : CommGroupScheme.groupHom fT ≫ e.hom ≫ iH = iH := by
    rw [← Category.assoc]
    change CommGroupScheme.groupHom (fT ≫ inv fT) ≫ iH = iH
    rw [IsIso.hom_inv_id]
    exact Category.id_comp iH
  have hjS : IsMaximalTorus (e.hom ≫ iH) := hiH.iso_comp e
  obtain ⟨p, hp⟩ := exists_isTorusProjection (K := K) hXH.reductive (e.hom ≫ iH) hjS
  -- Kottwitz's isomorphism: `kappa` is the unique family, hence surjective
  obtain ⟨⟨kappa0, hk0, hk0surj⟩, huniq⟩ := hK F K E hE
  have hkeq := huniq kappa kappa0 hkappa hk0
  subst hkeq
  obtain ⟨y, hy⟩ := (hk0surj XS.S hXS.isTorus).1 (BasicH1.mk E (𝟙 XS.S.toGrp) zS)
  refine ⟨a, b, ⟨δ, δK, d.conj, XS.S, hXS.isTorus, iS, TH, iH, fT, δH, κ, zS, e.hom ≫ iH, p, y,
    h1, d.conj_eq.trans h2, hiS, hiH, hfT, hadm, h8, h9, hκ, hκi, hzS, hj, hp, hy, ha, ?_⟩, rfl⟩
  -- the Newton point of `y` and the element `ȳ`
  obtain ⟨N, hN⟩ := exists_splitsAt (K := K) hXS.isTorus
  have hnewton := hkappa.newton XS.S hXS.isTorus y N hN zS hy.symm
  obtain ⟨k, m, hk, hkm⟩ := exists_nsmul_eq_of_dPoints_eval hXS.isTorus N N'
    (cocharacterNorm N y) (latticeMap cS lam) fun xD => (hnewton xD).symm.trans (hlam xD)
  obtain ⟨ybar, hybar⟩ := exists_ybar hsurj hXS N y fun w => by
    rw [← hnewton (phiToD w), ← hf.incl]
    exact comparisonCocycle_incl_mem hf c zS hzc w
  -- Proposition 3.2: `c = ι(ȳ)`
  let yt : YbarPlusTor (K := K) XS.q :=
    ⟨YbarPlus.mk XS.q ybar, ybarPlus_mk_mem_torsion XS.q N y ybar hybar⟩
  have hyt : iotaT XS hXS yt = c := by
    apply schemeMap_id_injective (W := W) XS.z (𝟙 _) XS.z (by simp)
    rw [hT F K W E f hf iotaT kappa hiota hkappa XS hXS y N hN ybar yt hybar rfl, hy, hzc]
  -- the compatibilities of `j_S` required by (4.7)
  have hzT : XS.z ≫ e.hom ≫ iH = (ζS ≪≫ ζ).hom ≫ XH.z :=
    IsCanonicalCenterEmbedding.comp_eq_iso ζS ζ hRef.center hXH.reductive hXH.central hiH hadm
      hzs hj
  have hcT : CommGroupScheme.groupHom cS ≫ e.hom ≫ iH = cH :=
    IsCanonicalCenterEmbedding.comp_eq hcan hXH.reductive hcH hiH hadm hcS hj
  have hqT : CommGroupScheme.groupHom XS.q ≫ jbar = (e.hom ≫ iH) ≫ XH.q := by
    rw [Category.assoc, ← hq, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (inv fT ≫ fT ≫ XS.q) ≫ jbar
    rw [IsIso.inv_hom_id_assoc]
  have hkm' : (k : ℤ) • cocharacterNorm N y = latticeMap cS (m • lam) := by
    rw [map_nsmul, natCast_zsmul, hkm]
  rw [hb, ← hyt]
  change sS (Multiplicative.ofAdd ((iotaT XS hXS).symm (iotaT XS hXS yt)).val) = _
  rw [Equiv.symm_apply_apply]
  change sS (Multiplicative.ofAdd (YbarPlus.mk XS.q ybar)) = _
  rw [hsS ybar]
  exact (hImage XS (ζS ≪≫ ζ) (e.hom ≫ iH) jbar cS p pbar N y ybar (m • lam) (k : ℤ) hXS hjS hzT
    hqT hcT hp hpbar hN (Nat.cast_ne_zero.mpr hk) hkm' hybar).symm

/-- The normalized transfer factors of rigid and of extended pure inner twists agree
("vs isocrystals", §4.2): `isocrystalFactorComparison_of` applied to Kottwitz's isomorphism
`kottwitzTorus` and to Proposition 3.2, `torusComparison`. -/
theorem isocrystalFactorComparison : IsocrystalFactorComparisonStatement.{u} :=
  isocrystalFactorComparison_of kottwitzTorus torusComparison

end Langlands.Endoscopy.Rigid
