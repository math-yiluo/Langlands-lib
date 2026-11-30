import Langlands.Geometry.Building.KPMinimalCongruentCentralizerStatements
import Langlands.Geometry.Building.ConjugateApartmentGaloisComparison
import Langlands.Geometry.Building.IntegerValuationBuildingComparison
import Langlands.Geometry.Building.UnramifiedGaloisFixedBuildingPointProof
import Langlands.Geometry.Building.UnramifiedValuationDescentProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Special-torus lifts of the centralizer building present the same point

Let `S` be a maximal split torus of a connected reductive group `G` over a nonarchimedean
local field `F`, `Z = Z_G(S)` its centralizer and `K = UnramifiedClosure F`. The apartment of
the centralizer building data `P.centralizerParahoricBuilding` is a single point
`x₀ = P.centralizerBuildingPoint`, because `S` is central in `Z` and so `(Z, S)` has no
relative roots. A special-torus lift `L` (`UnramifiedComparisonTorus.ApartmentLift`) consists
of an `F`-torus `T ⊇ S` of `Z` with `T_K` maximal split in `Z_K`, an apartment class for
`(Z_K, T_K)` satisfying V 6, and a map `L.e` from the apartment of `(Z, S)` to its apartment
whose values are `Gal(K/F)`-fixed. This module proves that for two lifts `L` and `L'` the
points `L.e x₀` and `L'.e x₀` present the same point of the building of `Z_K`
(`centralizerLift_isSameBuildingPoint`).

The image of `L.e x₀` is the only `Gal(K/F)`-fixed point of the reduced building of `L`
(`centralizerLift_galoisFixed_eq`). This combines the fixed-point theorem
`unramifiedGaloisFixedBuildingPoint` (KP §9.2–§9.3), the injectivity of field restriction on
fixed apartment points from `unramifiedValuationDescent` (KP §9.6), and the fact that every
element of `Z(F)` normalizes `S`. Two lifts are compared along a conjugation of their tori
over `K` (`maximalSplitTorusConjugacy`); this comparison is `Gal(K/F)`-equivariant
(`exists_galoisFixed_conjugate_preimage`), so it carries the fixed point of one lift to that
of the other.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
  {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G) (j : T'.toGrp ⟶ G)
  [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map i).hom.hom.left]
  [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map j).hom.hom.left]
  {ω : Kˣ → ℝ}
  (e : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T ≅
    (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
  (g : rationalPoints (baseChanged k K G))
  (h : (GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
      (GroupScheme.innerIso (baseChanged k K G) g).hom =
    CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map j)
  (D : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map i) ω)
  (D' : KPApartmentData
    (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω)

/-- Let `D'` be the transport of `D` along conjugation by `g`. If `p` is a
`Gal(K/k)`-fixed point of the reduced building of `D`, then `g⁻¹` times the transport of `p`
is a `Gal(K/k)`-fixed point of the reduced building of `D'`. -/
theorem galoisQuotientAction_inv_smul_transport
    (hDE : D.transport e (GroupScheme.innerIso (baseChanged k K G) g) h = D')
    (hD : GaloisStable k K i D) (hD' : GaloisStable k K j D')
    (p : D.ReducedBuilding)
    (hp : ∀ σ : K ≃ₐ[k] K, galoisQuotientAction k K i D hD σ p = p) (σ : K ≃ₐ[k] K) :
    galoisQuotientAction k K j D' hD' σ
        (g⁻¹ • Equiv.cast (congrArg (fun A : KPApartmentData
            (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
            ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω => A.ReducedBuilding) hDE)
          (D.reducedBuildingTransportEquiv e (GroupScheme.innerIso (baseChanged k K G) g) h p)) =
      g⁻¹ • Equiv.cast (congrArg (fun A : KPApartmentData
            (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T')
            ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω => A.ReducedBuilding) hDE)
          (D.reducedBuildingTransportEquiv e (GroupScheme.innerIso (baseChanged k K G) g) h p) := by
  subst hDE
  obtain ⟨q, hq, hqfix⟩ := exists_galoisFixed_conjugate_preimage k K i j e g h D hD hD' p hp
  have hq' : q = g⁻¹ •
      D.reducedBuildingTransportEquiv e (GroupScheme.innerIso (baseChanged k K G) g) h p := by
    rw [← hq]
    change q = g⁻¹ • D.reducedBuildingTransportEquiv e
      (GroupScheme.innerIso (baseChanged k K G) g) h
      (g • (D.reducedBuildingTransportEquiv e
        (GroupScheme.innerIso (baseChanged k K G) g) h).symm q)
    rw [D.reducedBuildingTransportEquiv_smul, Equiv.apply_symm_apply,
      rationalPoints_map_innerIso]
    change q = g⁻¹ • ((g * g * g⁻¹) • q)
    rw [smul_smul, show g⁻¹ * (g * g * g⁻¹) = 1 by group, one_smul]
  simp only [Equiv.cast_apply, cast_eq]
  rw [← hq']
  exact hqfix σ

end KPApartmentData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

local notation "K" => UnramifiedClosure F
local notation "PZ" => P.centralizerParahoricBuilding

attribute [local instance] centralizerAffineHom

private instance liftComparisonExtendedAffineHom
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) M).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd M.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- The maximal split torus `S` is central in `Z = Z_G(S)`. -/
theorem centralizer_s_isCentral : IsCentral P.centralizer.s := by
  have hfactor : torusCentralizerFactor P.i P.centralizer.isRepresentedBy = P.centralizer.s := by
    let : Mono P.centralizer.j.hom.hom := P.centralizer.isRepresentedBy.1
    let : Mono P.centralizer.j := (Grp.forget _).mono_of_mono_map
      (inferInstanceAs (Mono P.centralizer.j.hom.hom))
    apply (cancel_mono P.centralizer.j).mp
    rw [torusCentralizerFactor_comp, P.centralizer.comp_eq]
  rw [← hfactor]
  exact isCentral_torusCentralizerFactor P.i P.centralizer.isRepresentedBy

/-- The centralizer building data have no relative roots. -/
theorem centralizerParahoricBuilding_relativeRoots : relativeRoots (PZ).i = ∅ := by
  have : Smooth P.centralizer.Z.X.hom := (PZ).isConnectedReductive.smooth
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := root_restrict_eq_zero_of_isCentral (PZ).i (𝟙 (PZ).S)
    (PZ).isMaximalSplitTorus.isSplitSubtorus.1
    (by
      change IsCentral (𝟙 P.S.toGrp ≫ P.centralizer.s)
      rw [Category.id_comp]
      exact P.centralizer_s_isCentral) ha
  exact (mem_relativeRoots.mp ha).1 ((Category.id_comp a).symm.trans h)

/-- Every point of `Z(F)` normalizes `S`. -/
theorem centralizerParahoricBuilding_normalizerPoints :
    normalizerPoints (PZ).i = ⊤ := by
  apply top_unique
  have hcentralizer : centralizerPoints (PZ).i = ⊤ := by
    change centralizerPoints P.centralizer.s = ⊤
    rw [← torusCentralizer_carrier_base,
      (isCentral_iff_torusCentralizer_eq_top _).mp P.centralizer_s_isCentral]
    rfl
  rw [← hcentralizer]
  exact centralizerPoints_le_normalizerPoints _

/-- The apartment of the centralizer building data is a single point. -/
theorem eq_centralizerBuildingPoint (x : (PZ).Apartment) : x = P.centralizerBuildingPoint :=
  @Subsingleton.elim _ ((PZ).apartment.subsingleton_apartment_of_relativeRoots_eq_empty
    P.centralizerParahoricBuilding_relativeRoots) x _

variable {P}

/-- The apartment class of a lift is `Gal(K/F)`-stable: it contains the fixed point
`L.e x₀`. -/
theorem centralizerLift_galoisStable {t : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) : KPApartmentData.GaloisStable F K t.iT L.apartment :=
  (KPApartmentData.galoisStable_iff_equipollent F K t.iT L.apartment
    (L.e P.centralizerBuildingPoint)).2 fun σ => by
      rw [L.fixed P.centralizerBuildingPoint σ]
      exact Equipollent.refl _

/-- The point `L.e x₀` is the only `Gal(K/F)`-fixed point of the apartment of a lift: by
valuation descent, fixed points are determined by their restriction to `S` and `F`, and
there is only one such restriction since `Z` has no relative roots. -/
theorem centralizerLift_eq_e_of_fixed {t : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (x : L.apartment.Apartment)
    (hx : ∀ σ : K ≃ₐ[F] K,
      RootFunctionFamily.galoisAction F K t.T P.centralizer.Z σ x.val = x.val) :
    x = L.e P.centralizerBuildingPoint := by
  obtain ⟨DS, -, -, hcarrier, hinj, -⟩ := unramifiedValuationDescent F P.centralizer.Z
    (PZ).isConnectedReductive (PZ).S (PZ).i (PZ).isMaximalSplitTorus t.T t.iT t.f t.factor
    t.isMaximalSplitTorus L.oppositeFactorPairs L.apartment L.centralizer L.isOmegaCompatible
  have hDS := KPApartmentData.carrier_eq_singleton_of_relativeRoots_eq_empty DS
    P.centralizerParahoricBuilding_relativeRoots
  apply hinj x (L.e P.centralizerBuildingPoint) hx (L.fixed _)
  have h1 := (hcarrier _).2 ⟨x, hx, rfl⟩
  have h2 := (hcarrier _).2 ⟨L.e P.centralizerBuildingPoint, L.fixed _, rfl⟩
  rw [hDS] at h1 h2
  exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm

/-- `Z(F)` fixes the image of `L.e x₀` in the reduced building of a lift. -/
theorem centralizerLift_smul_apartmentMap {t : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (z : rationalPoints P.centralizer.Z) :
    rationalExtend F K P.centralizer.Z z •
        L.apartment.apartmentMap (L.e P.centralizerBuildingPoint) =
      L.apartment.apartmentMap (L.e P.centralizerBuildingPoint) := by
  have hz : z ∈ normalizerPoints (PZ).i := by
    rw [P.centralizerParahoricBuilding_normalizerPoints]
    exact Subgroup.mem_top z
  have h := L.normalizer ⟨z, hz⟩ P.centralizerBuildingPoint
  have hx : (⟨z, hz⟩ : normalizerPoints (PZ).i) • P.centralizerBuildingPoint =
      P.centralizerBuildingPoint :=
    P.eq_centralizerBuildingPoint _
  rw [hx] at h
  exact h.symm

/-- **The fixed point of a lift.** The image of `L.e x₀` is the only `Gal(K/F)`-fixed
point of the reduced building of a lift (KP §9.2–§9.3 for the anisotropic-modulo-centre
group `Z`). -/
theorem centralizerLift_galoisFixed_eq {t : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (y : L.apartment.ReducedBuilding)
    (hy : ∀ σ : K ≃ₐ[F] K, KPApartmentData.galoisQuotientAction F K t.iT L.apartment
      (centralizerLift_galoisStable L) σ y = y) :
    y = L.apartment.apartmentMap (L.e P.centralizerBuildingPoint) := by
  obtain ⟨z, x, hx, rfl⟩ := unramifiedGaloisFixedBuildingPoint F P.centralizer.Z
    (PZ).isConnectedReductive (PZ).S (PZ).i (PZ).isMaximalSplitTorus t.T t.iT t.f t.factor
    t.isMaximalSplitTorus L.apartment L.centralizer L.isOmegaCompatible
    (centralizerLift_galoisStable L) y hy
  rw [centralizerLift_eq_e_of_fixed L x hx]
  exact centralizerLift_smul_apartmentMap L z

/-- The image of `L.e x₀` is `Gal(K/F)`-fixed. -/
theorem centralizerLift_apartmentMap_fixed {t : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (σ : K ≃ₐ[F] K) :
    KPApartmentData.galoisQuotientAction F K t.iT L.apartment
        (centralizerLift_galoisStable L) σ
        (L.apartment.apartmentMap (L.e P.centralizerBuildingPoint)) =
      L.apartment.apartmentMap (L.e P.centralizerBuildingPoint) := by
  rw [KPApartmentData.galoisQuotientAction_apartmentMap]
  congr 1
  exact KPApartmentData.Apartment.ext (L.fixed P.centralizerBuildingPoint σ)

/-- **Two lifts present the same point.** For special-torus lifts `L` and `L'` of the
building of `Z`, the points `L.e x₀` and `L'.e x₀` present the same point of the building of
`Z_K`. -/
theorem centralizerLift_isSameBuildingPoint {t t' : (PZ).UnramifiedComparisonTorus}
    (L : t.ApartmentLift) (L' : t'.ApartmentLift) :
    L.buildingData.IsSameBuildingPoint L'.buildingData (L.e P.centralizerBuildingPoint)
      (L'.e P.centralizerBuildingPoint) := by
  obtain ⟨g, e₀, he₀⟩ := (maximalSplitTorusConjugacy K _
    L.buildingData.isConnectedReductive).1 t.upstairsTorus t'.upstairsTorus
    t.upstairsInclusion t'.upstairsInclusion t.isMaximalSplitTorus t'.isMaximalSplitTorus
  let e := CommGroupScheme.isoOfGroupIso e₀
  have he : L.buildingData.i ≫ (GroupScheme.innerIso _ g).hom =
      CommGroupScheme.groupHom e.hom ≫ L'.buildingData.i := he₀
  refine ⟨g, e, he, ?_⟩
  have hDE := IntegerValuationBuildingData.transport_apartment_eq L.buildingData
    L'.buildingData e (GroupScheme.innerIso _ g) he
  have hfix := KPApartmentData.galoisQuotientAction_inv_smul_transport F K t.iT t'.iT e g he
    L.apartment L'.apartment hDE (centralizerLift_galoisStable L)
    (centralizerLift_galoisStable L')
    (L.apartment.apartmentMap (L.e P.centralizerBuildingPoint))
    (centralizerLift_apartmentMap_fixed L)
  have hy := centralizerLift_galoisFixed_eq L' _ hfix
  change Equiv.cast (congrArg (fun A : KPApartmentData
      (S := t'.upstairsTorus) t'.upstairsInclusion
      (IntegerValuation.order (MaximalUnramified.valuation F)) => A.ReducedBuilding) hDE)
    (L.apartment.reducedBuildingTransportEquiv e (GroupScheme.innerIso _ g) he
      (L.apartment.apartmentMap (L.e P.centralizerBuildingPoint))) = g • _
  exact (smul_inv_smul g _).symm.trans (congrArg (fun y => g • y) hy)

end ParahoricBuildingData

end Langlands.Geometry.Building
