import Langlands.Endoscopy.Rigid.SL2ConjugationReduction
import Langlands.Endoscopy.Rigid.SL2PairingLifts
import Langlands.Endoscopy.Rigid.SL2PairingRefinement

/-! # Proof: conjugation by `GL₂` or `D^×` changes (5.1) for `SL₂` by the quadratic character -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.Data.SL2EllipticTorus
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxHeartbeats 100000 in
open Classical in
/-- **Dependence of (5.1) on the `G'(F)`-conjugacy class** (`SL2RigidConjugationStatement`):
conjugating `δ'` by `x` with `x⁻¹ σ(x)` central multiplies the values of (5.1) by `η(a)`. -/
theorem sl2RigidConjugation : SL2RigidConjugationStatement.{u} := by
  intro F K _ _ _ _ _ _ inv₀ _ W _ iotaT hι hsurj E _ _ _ h₂ τ WF _ _ _ q hq XG _ _ hXG dG jG xG
    XH _ _ _ hXH dH jH xH ℓ ζ s hSL hcard hnorm hD Δ t gH δ' δ'₂ x r a hx hr hxr hδ v hv
  obtain ⟨a', b, hab, rfl⟩ := hv
  have hlc := isLocallyConstant_smul_of_stabilizer x r hxr
  obtain ⟨δK, XS, hXS, ζS, iS, TH, iH, f, κ, hκ, hκσ, jbar, sS, -, h4, h5, -, -, -, h13, h14,
    hterms⟩ := isRigidFactorTerms_conj iotaT hι.additive hsurj XG hXG dG XH hXH dH ℓ s t Δ gH
      δ' δ'₂ x hx hlc hδ a' b hab
  -- the isomorphism `S ≅ E¹`
  obtain ⟨φH⟩ := hnorm
  obtain ⟨φG⟩ := hSL
  have hTH : IsTorus XH.G := IsTorus.of_iso φH (WeilGm.normOne_isTorus_of_finite_separable F E)
  have : IsIso iH := h4.isIso_of_torus hTH
  have : IsIso f := h5
  let e : XS.S.toGrp ≅ WeilGm.normOne (CommRingCat.of F) E :=
    ({ hom := CommGroupScheme.groupHom f
       inv := CommGroupScheme.groupHom (inv f)
       hom_inv_id := congrArg Additive.toMul (IsIso.hom_inv_id f)
       inv_hom_id := congrArg Additive.toMul (IsIso.inv_hom_id f) } :
        TH.toGrp ≅ XS.S.toGrp).symm ≪≫ asIso iH ≪≫ φH
  -- the Kummer cocycle `ε` of `r`
  set zc := conjRigidCocycle (ZS := pointSubgroup K XS.z) κ hκ hκσ t hx hlc with hzc
  have hε := conjTorusValue_mul κ hκ hκσ t hx
  have hsq := conjTorusValue_sq κ hκ φG t hx
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply a.ne_zero
    apply (algebraMap F K).injective
    rw [← hr, map_zero, zero_pow two_ne_zero]
  let ρ : Kˣ := Units.mk0 r hr0
  have hρ : ρ ^ 2 = Units.map (algebraMap F K).toMonoidHom a := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hr]
    rfl
  have h1 : ∀ σ, conjTorusValue κ hκ t hx σ = 1 ↔ σ (ρ : K) = ρ := fun σ =>
    (conjTorusValue_eq_one_iff κ hκ t hx σ).trans (hxr σ)
  -- the pairing of its class with `ṡ_S`
  have hP : torusPairing iotaT XS hXS (RigidH1.mk W zc) sS =
      if a ∈ (Units.map (Algebra.norm F : E →* F)).range then 1 else -1 := by
    split_ifs with ha
    · obtain ⟨y, hy⟩ := exists_coboundary_of_mem_range_norm h₂ e _ hε a ρ hρ h1 hsq ha
      rw [(conjRigidCocycle_mk_eq_one_iff κ hκ hκσ t hx hlc).2 ⟨y, hy⟩]
      exact torusPairing_one hι.additive XS hXS sS
    · have hk : RigidH1.mk W zc ≠ 1 := fun hk => ha (by
        obtain ⟨y, hy⟩ := (conjRigidCocycle_mk_eq_one_iff κ hκ hκσ t hx hlc).1 hk
        exact mem_range_norm_of_coboundary h₂ e _ hε a ρ hρ h1 hsq y hy)
      obtain ⟨ybar, hy⟩ :=
        Submodule.mkQ_surjective _ ((iotaT XS hXS).symm (RigidH1.mk W zc)).val
      have hy' : YbarPlus.mk XS.q ybar = ((iotaT XS hXS).symm (RigidH1.mk W zc)).val := hy
      have hres : restrictCocycle W zc = 1 := by
        refine MonoidHom.ext fun w => ?_
        change conjTorusValue κ hκ t hx (W.proj (W.incl w)) = 1
        rw [conjTorusValue_eq_one_iff, W.proj_incl, one_smul]
      obtain ⟨d, rfl⟩ :=
        exists_latticeMap_eq_of_restrictCocycle_eq_one hι hsurj h₂ τ hXS e zc ybar hy' hres
      -- the sign of `ṡ_S` on the image of `X_*(S)`
      have hex := exists_sS_latticeMap_ne_one hXH s iH f jbar sS h13 h14
        (hD.centerImage_ne_one (quadraticDatum_s_ne_one τ q hq h₂))
      obtain ⟨σ0, hσ0⟩ : ∃ σ0, σ0 ∉ ((quadraticSubgroup h₂ τ : OpenNormalSubgroup (K ≃ₐ[F] K)) :
          Subgroup (K ≃ₐ[F] K)) := by
        have hne : ((quadraticSubgroup h₂ τ : OpenNormalSubgroup (K ≃ₐ[F] K)) :
            Subgroup (K ≃ₐ[F] K)) ≠ ⊤ := fun h => by
          have hidx := quadraticSubgroup_index h₂ τ
          rw [h, Subgroup.index_top] at hidx
          exact absurd hidx (by norm_num)
        obtain ⟨σ0, -, hσ0⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hne)
        exact ⟨σ0, hσ0⟩
      have hσ : ∀ y, LocalDuality.torusAction F K XS.S σ0 y = -y := fun y => by
        rw [normOne_torusAction h₂ τ e σ0 y]
        split_ifs with h
        · exact absurd ((mem_quadraticSubgroup h₂ τ σ0).2 h) hσ0
        · rfl
      have hsign := sS_latticeMap_eq_neg_one_zpow sS σ0 hσ (normOneCoordinate h₂ τ e) hex
      rw [torusPairing, ← hy', hsign d]
      rcases Int.even_or_odd (normOneCoordinate h₂ τ e d) with ⟨m, hm⟩ | hodd
      · exfalso
        apply hk
        let d' := (normOneCoordinate h₂ τ e).symm m
        have hdd' : d = (2 : ℤ) • d' := by
          apply (normOneCoordinate h₂ τ e).injective
          rw [map_zsmul, AddEquiv.apply_symm_apply, hm, smul_eq_mul, two_mul]
        have h0 : (iotaT XS hXS).symm (RigidH1.mk W zc) = 0 := by
          apply Subtype.ext
          rw [← hy', hdd', ZeroMemClass.coe_zero]
          exact (Submodule.Quotient.mk_eq_zero _).2
            (latticeMap_two_smul_mem_augmentationImage XS.q σ0 hσ d')
        have h0' := congrArg (iotaT XS hXS) h0
        rw [Equiv.apply_symm_apply] at h0'
        rw [h0']
        exact torusFamily_zero hι.additive XS hXS
      · exact hodd.neg_one_zpow
  refine ⟨a', b * torusPairing iotaT XS hXS (RigidH1.mk W zc) sS, hterms, ?_⟩
  rw [hP]
  split_ifs <;> simp

end Langlands.Endoscopy.Rigid.SL2
