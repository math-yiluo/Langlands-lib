import Langlands.Endoscopy.Weighted.CoverPowerSection
import Langlands.Endoscopy.Weighted.CoverReductionProof
import Langlands.GroupScheme.IntegralModel.TorusModelPowerIntegrality

/-! # A central product reduction retaining its power section -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie
open GroupScheme CentralProjection CharZeroLocalField

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G D H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {d : D ⟶ G} {π : H ⟶ D} {i : H ⟶ G}
  {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}

/-- Additional properties of a chosen reduction. The centre has toric special
fiber and the product has a power section with exponent prime to the residue prime. -/
structure CoverReduction.PowerData (A : CoverReduction i M N) where
  special : IsTorus ((baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj A.O.group)
  iso : IsCentralIsogeny (prodHom A.z i (A.central.commute_values _))
  n : ℕ
  coprime : (residueChar F).Coprime n
  sectionMap : PowerSection (prodHom A.z i (A.central.commute_values _)) n

namespace CoverReduction.PowerData
variable {A : CoverReduction i M N} (B : A.PowerData)

include B in
theorem center_integral {a : rationalPoints A.Z} {m : ℕ} (hm : m ≠ 0)
    (h : a ^ m ∈ A.O.integralPoints) : a ∈ A.O.integralPoints :=
  A.O.mem_integralPoints_of_pow_mem_of_isTorus_special
    (A.reductive.isConnectedReductive_algebraMap F |>.of_iso A.O.genericIso.symm) B.special hm h

end CoverReduction.PowerData

/-- Retain the relative torus and generic isogeny when realizing the étale
reduction. The same dimension bound supplies the power exponent. -/
theorem exists_power_reduction [CharZero F] (hc : IsSimplyConnectedDerivedCover d π)
    (hM : IsReductive M.group) (hN : IsReductive N.group) (ih : N.Hom M (π ≫ d))
    (hb : WaldspurgerGroupBound F G) :
    ∃ A : CoverReduction (π ≫ d) M N, Nonempty A.PowerData := by
  obtain ⟨J, j, ⟨hj, hnj, hJ, hss, Q, q, hQ, hq⟩, -⟩ := relativeDerivedGroup _ M.group hM
  obtain ⟨⟨Z, z, hz⟩, hm⟩ := reductiveDerivedCentralIsogeny _ M.group hM
  let b := Spec.algebraMap (↥𝒪[F]) F
  have hjη : IsDerivedSubgroup ((baseChange b).map j ≫ M.genericIso.hom) :=
    (isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient j hj hJ hss q hQ hq b
      ).comp_iso_via_comap M.genericIso
  have he := IntegralIsogeny.covered hz.2.1 hz.1 hc hjη
    (hm _ j hj hnj hJ hss _ q hQ hq _ z hz.2.1 hz).1
  have hO := hz.2.2.1.isReductive
  have := hO.isAffineHom
  have := hO.smooth
  let O : LocalFieldIntegralModel F ((baseChange b).obj Z) :=
    { group := Z, genericIso := Iso.refl _ }
  let t := (baseChange b).map z ≫ M.genericIso.hom
  let it : O.Hom M t := ⟨z, (Category.id_comp _).symm⟩
  have ht : IsCentral t := (hz.2.1.baseChange b).comp_iso M.genericIso
  have htclosed : IsClosedSubgroup t := (hz.1.baseChange b).comp_iso M.genericIso
  have hp := IntegralIsogeny.integral hz.2.1 hO hM hN ih he
  have hG := (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  have hT := (hz.2.2.1.baseChange b).isTorus
  have := hG.smooth
  have := hT.smooth
  have := (hN.isConnectedReductive_algebraMap F).of_iso N.genericIso.symm |>.smooth
  have := (hO.isConnectedReductive_algebraMap F).of_iso O.genericIso.symm |>.isAffineHom
  have hprime := residueChar_prime F
  obtain ⟨n, hn, hk⟩ := IntegralIsogeny.generic_killed
    hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple ht htclosed he hprime
    (cover_dimension_lt hG hc hb)
  obtain ⟨sec⟩ := exists_powerSection he hk
  have het := cover_product_etale hc hM hN hO hb ht htclosed he it ih hz.2.1 hp
  let g := ModelReduction.ofSmooth M hM.smooth
  let a := ModelReduction.ofSmooth O hO.smooth
  let h := ModelReduction.ofSmooth N hN.smooth
  let r := IntegralModel.residueBaseMap (↥𝒪[F])
  have hr : IsCentral it.specialFibreMap := hz.2.1.baseChange r
  have hres : IsIsogeny (prodHom it.specialFibreMap ih.specialFibreMap (hr.commute_values _)) :=
    CoverProduct.baseChange_isogeny it.hom ih.hom hz.2.1 r hp
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  let A : CoverReduction (π ≫ d) M N := {
    Z := (baseChange b).obj Z
    torus := hT
    z := t
    central := ht
    closed := htclosed
    lie := CoverDifferential.central_range hc ht he
    O := O
    reductive := hO
    iz := it
    ih := ih
    g := g
    zmodel := a
    h := h
    iso := CoverProduct.residue (AlgebraicClosure 𝓀[F]) it.specialFibreMap ih.specialFibreMap hr hres
    residue := fun _ _ => rfl
    f := CoverProduct.multiply t (π ≫ d) ht _
    prod := fun _ _ => rfl
    fibers := CoverProduct.integralFibers it ih ht hz.2.1 hp.1 het g a h }
  exact ⟨A, ⟨⟨(hz.2.2.1.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).isTorus, he, n,
    hprime.coprime_iff_not_dvd.mpr hn, sec⟩⟩⟩

end Langlands.Endoscopy.Weighted.RationalLie
