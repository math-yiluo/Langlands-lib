import Langlands.Geometry.Building.QuasiSplitChevalleyTower
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Torus.SplitPartCharacterGalois

/-! # The unadjusted relative Chevalley point under scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000

attribute [local instance] GaloisPinningData.baseChangeIsAffineHom

private theorem restricted_value_eq {F : Type u} [Field F]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    {i : T.toGrp ⟶ H} [Mono i.hom.hom.left] {φ : RootFunctionFamily T H}
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i) (hφ : IsRootDatumValuation i φ)
    (d : S ⟶ T) {b b' : characterLattice S} {g g' : rationalPoints H}
    (hroot : b' ∈ relativeRoots (CommGroupScheme.groupHom d ≫ i) ↔
      b ∈ relativeRoots (CommGroupScheme.groupHom d ≫ i))
    (hdepth : ∀ r : ℝ, g' ∈ torusRestrictedRootDepthSubgroup hφ d b' r ↔
      g ∈ torusRestrictedRootDepthSubgroup hφ d b r) :
    torusRestrictedRootFunctionFamily hS hT hE hφ d b' g' =
      torusRestrictedRootFunctionFamily hS hT hE hφ d b g := by
  by_cases hr : b ∈ relativeRoots (CommGroupScheme.groupHom d ≫ i)
  · have hr' := hroot.mpr hr
    have hgroup : g' ∈ rootGroupPoints (CommGroupScheme.groupHom d ≫ i) b' ↔
        g ∈ rootGroupPoints (CommGroupScheme.groupHom d ≫ i) b :=
      (mem_rootGroupPoints_iff_exists_torusRestrictedRootDepth hS hT hE hφ d b' hr'.1 g').trans
        ((exists_congr hdepth).trans
          (mem_rootGroupPoints_iff_exists_torusRestrictedRootDepth hS hT hE hφ d b hr.1 g).symm)
    by_cases hg : g ∈ rootGroupPoints (CommGroupScheme.groupHom d ≫ i) b
    · apply WithTop.eq_of_forall_coe_le_iff
      intro r
      exact (le_torusRestrictedRootFunctionFamily_iff hS hT hE hφ d b' hr' g'
        (hgroup.mpr hg) r).trans ((hdepth r).trans
          (le_torusRestrictedRootFunctionFamily_iff hS hT hE hφ d b hr g hg r).symm)
    · exact (torusRestrictedRootFunctionFamily_eq_top_of_not_mem hS hT hE hφ d b'
        g' (fun h => hg (hgroup.mp h))).trans
        (torusRestrictedRootFunctionFamily_eq_top_of_not_mem hS hT hE hφ d b g hg).symm
  · exact (torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots hS hT hE hφ d b'
      (fun h => hr (hroot.mp h)) g').trans
      (torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots hS hT hE hφ d b hr g).symm

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [IsGalois k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  {S : CommGroupScheme (Spec (CommRingCat.of ℓ))}

local notation "Pℓ" => GaloisCompatiblePinningData.baseChangeTower ℓ P
local notation "Tℓ" => CategoryTheory.Functor.obj
  (CommGroupScheme.baseChange (algebraBaseMap k ℓ)) P.torus
local notation "TℓK" => CategoryTheory.Functor.obj
  (CommGroupScheme.baseChange (algebraBaseMap ℓ K)) Tℓ
local notation "T_K" => CategoryTheory.Functor.obj
  (CommGroupScheme.baseChange (algebraBaseMap k K)) P.torus
local notation "Gℓ" => baseChanged k ℓ G
local notation "GℓK" => baseChanged ℓ K Gℓ
local notation "G_K" => baseChanged k K G
local notation "jℓK" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap ℓ K))
  (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k ℓ)) P.inclusion)
local notation "e" => torusTowerIso k ℓ K P.torus
local notation "f" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "hsq" => towerBaseChangeIso_square k ℓ K P.inclusion
local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "o" => henselianSplitChevalleyOrigin hvℓ hHℓ (Pℓ)
local notation "σℓ" τ => AlgEquiv.restrictNormal τ ℓ
local notation "ρ" => characterLattice.galoisRepresentation k K P.torus
local notation "ρℓ" => characterLattice.galoisRepresentation k ℓ P.torus
local notation "bK" => characterLattice.baseChange (algebraBaseMap ℓ K) S

variable (a : S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)
  (ha : IsLargestSplitSubtorus (CommGroupScheme.groupHom a))

local notation "aK" => CategoryTheory.Functor.map
  (CommGroupScheme.baseChange (algebraBaseMap ℓ K)) a
local notation "toIterated" => rationalPoints.map (Iso.hom f)
local notation "pointAction" => rationalConjugate k K G

private instance iteratedInclusionMono : Mono (jℓK).hom.hom.left := by
  let : IsClosedImmersion (jℓK).hom.hom.left := (Pℓ).isMaximalTorus_baseChange.2.1
  infer_instance

private theorem iteratedOriginIsValuation :
    IsRootDatumValuation (S := TℓK) (G := GℓK) (i := jℓK) (o).val :=
  (o).isValuation

local notation "hOrigin" => iteratedOriginIsValuation hv hH P

private theorem rationalPoints_map_bijective {F : Type u} [Field F]
    {H H' : GroupScheme (Spec (CommRingCat.of F))} (i : H ≅ H') :
    Function.Bijective (rationalPoints.map i.hom) :=
  (rationalPoints.mapEquiv i).bijective

private theorem rationalPoints_map_inv_eq_of_hom_eq {F : Type u} [Field F]
    {H H' : GroupScheme (Spec (CommRingCat.of F))} (i : H ≅ H')
    {x : rationalPoints H} {y : rationalPoints H'} (h : rationalPoints.map i.hom x = y) :
    rationalPoints.map i.inv y = x :=
  (congrArg (rationalPoints.map i.inv) h.symm).trans
    ((rationalPoints.mapEquiv i).symm_apply_apply x)

private theorem le_map_of_comap_le {F : Type u} [Field F]
    {A B : GroupScheme (Spec (CommRingCat.of F))}
    {p : rationalPoints A →* rationalPoints B} (hp : Function.Surjective p)
    {U : Subgroup (rationalPoints B)} {W : Subgroup (rationalPoints A)}
    (h : U.comap p ≤ W) : U ≤ W.map p := by
  intro y hy
  obtain ⟨x, rfl⟩ := hp y
  exact Subgroup.mem_map.mpr ⟨x, h (Subgroup.mem_comap.mpr hy), rfl⟩

private def subgroupPointPreimage {F : Type u} [Field F]
    {A B : GroupScheme (Spec (CommRingCat.of F))}
    (p : rationalPoints A →* rationalPoints B) (act : MulAut (rationalPoints A))
    (V : Subgroup (rationalPoints B)) : Subgroup (rationalPoints A) :=
  V.comap (p.comp act.toMonoidHom)

private theorem mem_subgroupPointPreimage {F : Type u} [Field F]
    {A B : GroupScheme (Spec (CommRingCat.of F))}
    (p : rationalPoints A →* rationalPoints B) (act : MulAut (rationalPoints A))
    (V : Subgroup (rationalPoints B)) (x : rationalPoints A) :
    x ∈ subgroupPointPreimage (A := A) (B := B) p act V ↔ p (act x) ∈ V :=
  Iff.rfl

private theorem iteratedCharacter_root (τ : K ≃ₐ[k] K) (χ : characterLattice T_K)
    (hχ : characterLattice.congr e χ ∈ relativeRoots jℓK) :
    characterLattice.congr e (ρ τ χ) ∈ relativeRoots jℓK := by
  have hr := (roots_mem_of_transport_iff e f hsq χ).mp hχ
  exact (roots_mem_of_transport_iff e f hsq _).mpr ((mem_roots_galois_iff k K P.inclusion τ χ).mpr hr)

section Restriction

variable [IsAffineHom ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).X.hom]
  [LocallyOfFiniteType ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).X.hom]

private theorem inverse_restriction_test (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ}
    {n : ℕ} {b : characterLattice S} (hb : a ≫ c = n • b) :
    a ≫ ρℓ (σℓ (τ⁻¹)) (ρℓ (σℓ τ) c) = n • b := by
  change a ≫ ρℓ (AlgEquiv.restrictNormalHom ℓ τ⁻¹)
    (ρℓ (AlgEquiv.restrictNormalHom ℓ τ) c) = _
  rwa [map_inv, Representation.inv_self_apply]

include ha in
private theorem iteratedCharacter_restrict (hT : IsTorus (Tℓ).toGrp)
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (χ : characterLattice T_K) (m : ℕ) (hχ : aK ≫ characterLattice.congr e χ = m • bK b) :
    aK ≫ characterLattice.congr e (ρ τ χ) = m • bK b' := by
  have heq := SplitPartCharacter.restrict_eq_tower_map (k := k) (K := K) (T := P.torus) a χ
  have hr := SplitPartCharacter.restrict_galois_of_nsmul a ha hT τ hn hb hb' χ m
    (heq.trans hχ)
  rw [SplitPartCharacter.restrict_eq_tower_map] at hr
  exact hr

include ha in
private theorem iteratedRoot_restrict (hT : IsTorus (Tℓ).toGrp)
    [LocallyOfFiniteType (GℓK).X.hom]
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (hroot : bK b ∈ relativeRoots (CommGroupScheme.groupHom aK ≫ jℓK)) :
    bK b' ∈ relativeRoots (CommGroupScheme.groupHom aK ≫ jℓK) := by
  have hS := ha.1.1.baseChange (algebraBaseMap ℓ K)
  let liftRoot := mem_roots_comp_iff (Pℓ).isSplitTorus_baseChange hS aK jℓK
  obtain ⟨hb0, χ, hχ, heq⟩ := (liftRoot (bK b)).mp hroot
  obtain ⟨χ, rfl⟩ := (characterLattice.congr e).surjective χ
  refine (liftRoot (bK b')).mpr
    ⟨?_, characterLattice.congr e (ρ τ χ), iteratedCharacter_root P τ χ hχ, ?_⟩
  · intro hb'0
    have hz₀ : aK ≫ characterLattice.congr e 0 = 1 • bK b' := by
      rw [(characterLattice.congr e).map_zero, hb'0, one_nsmul]
      exact (characterLattice.precompose aK).map_zero
    have hz := iteratedCharacter_restrict P a ha hT τ⁻¹ hn hb'
      (inverse_restriction_test P a τ hb) 0 1 hz₀
    rw [(ρ τ⁻¹).map_zero, (characterLattice.congr e).map_zero, one_nsmul] at hz
    exact hb0 (hz.symm.trans (characterLattice.precompose aK).map_zero)
  · exact (iteratedCharacter_restrict P a ha hT τ hn hb hb' χ 1
      (by rwa [one_nsmul])).trans (one_nsmul _)

private def iteratedRestrictedChevalleyDepth (b : characterLattice S) (r : ℝ) :
    Subgroup (rationalPoints GℓK) :=
  torusRestrictedRootDepthSubgroup hOrigin aK (bK b) r

local notation "depth" => iteratedRestrictedChevalleyDepth (ℓ := ℓ) hv hH P a

private theorem iteratedFiltration_le_depth (b : characterLattice S) (r : ℝ)
    {χ : characterLattice TℓK} {m : ℕ} (hχ : χ ∈ relativeRoots jℓK)
    (hm : 0 < m) (heq : aK ≫ χ = m • bK b) :
    (hOrigin).filtrationSubgroup χ (m * r) ≤ depth b r :=
  le_iSup_of_le χ (le_iSup_of_le hχ (le_iSup_of_le m
    (le_iSup_of_le hm (le_iSup_of_le heq le_rfl))))

include ha in
private theorem transported_filtration_mem_depth (hT : IsTorus (Tℓ).toGrp)
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (r : ℝ) (χ : characterLattice T_K)
    (hχ : characterLattice.congr e χ ∈ relativeRoots jℓK)
    (m : ℕ) (hm : 0 < m) (heq : aK ≫ characterLattice.congr e χ = m • bK b)
    (z : rationalPoints G_K)
    (hz : toIterated z ∈ (hOrigin).filtrationSubgroup (characterLattice.congr e χ) (m * r)) :
    toIterated (pointAction τ z) ∈ depth b' r := by
  have hs := iteratedFiltration_le_depth hv hH P a b' r (iteratedCharacter_root P τ χ hχ)
    hm (iteratedCharacter_restrict P a ha hT τ hn hb hb' χ m heq)
  exact hs ((henselianSplitChevalleyOrigin_tower_conjugate_mem_rootFiltration_iff
    (ℓ := ℓ) hv hH P τ χ z (m * r)).mpr hz)

local notation "depthPreimage[" τ "," b "," r "]" =>
  subgroupPointPreimage (A := G_K) (B := GℓK) toIterated (pointAction τ) (depth b r)

private theorem mem_depthPreimage_iff (τ : K ≃ₐ[k] K)
    (b : characterLattice S) (r : ℝ) (z : rationalPoints G_K) :
    z ∈ depthPreimage[τ, b, r] ↔ toIterated (pointAction τ z) ∈ depth b r :=
  mem_subgroupPointPreimage (A := G_K) (B := GℓK) toIterated (pointAction τ) (depth b r) z

include ha in
private theorem transported_filtration_comap_le_depthPreimage (hT : IsTorus (Tℓ).toGrp)
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (r : ℝ) (χ : characterLattice T_K)
    (hχ : characterLattice.congr e χ ∈ relativeRoots jℓK)
    (m : ℕ) (hm : 0 < m) (heq : aK ≫ characterLattice.congr e χ = m • bK b) :
    ((hOrigin).filtrationSubgroup (characterLattice.congr e χ) (m * r)).comap toIterated ≤
      depthPreimage[τ, b', r] := by
  intro z hz
  exact (mem_depthPreimage_iff hv hH P a τ b' r z).mpr
    (transported_filtration_mem_depth hv hH P a ha hT τ hn hb hb' r χ hχ m hm heq z
      (Subgroup.mem_comap.mp hz))

include ha in
private theorem transported_mem_depth (hT : IsTorus (Tℓ).toGrp)
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (g : rationalPoints G_K) (r : ℝ) (hg : toIterated g ∈ depth b r) :
    toIterated (pointAction τ g) ∈ depth b' r := by
  let F (χ : characterLattice TℓK) : Subgroup (rationalPoints GℓK) :=
    ⨆ (_ : χ ∈ relativeRoots jℓK) (m : ℕ) (_ : 0 < m) (_ : aK ≫ χ = m • bK b),
      (hOrigin).filtrationSubgroup χ (m * r)
  have hBound : depth b r ≤ (depthPreimage[τ, b', r]).map toIterated := by
    as_aux_lemma =>
      change (⨆ χ, F χ) ≤ _
      refine ((characterLattice.congr e).surjective.iSup_comp F).ge.trans ?_
      refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m =>
        iSup_le fun hm => iSup_le fun heq => ?_
      exact le_map_of_comap_le (A := G_K) (B := GℓK) (rationalPoints_map_bijective f).2
        (transported_filtration_comap_le_depthPreimage hv hH P a ha hT τ hn hb hb' r χ hχ m hm heq)
  exact (mem_depthPreimage_iff hv hH P a τ b' r g).mp
    ((Subgroup.mem_map_iff_mem (K := depthPreimage[τ, b', r])
      (rationalPoints_map_bijective f).1).mp (hBound hg))

include ha in
private theorem transported_mem_depth_iff (hT : IsTorus (Tℓ).toGrp)
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (g : rationalPoints G_K) (r : ℝ) :
    toIterated (rationalConjugate k K G τ g) ∈ depth b' r ↔ toIterated g ∈ depth b r := by
  refine ⟨fun hg' => ?_, transported_mem_depth hv hH P a ha hT τ hn hb hb' g r⟩
  have hback : rationalConjugate k K G τ⁻¹ (rationalConjugate k K G τ g) = g := by
    rw [← rationalConjugate_mul, inv_mul_cancel, rationalConjugate_one]
  exact hback ▸ transported_mem_depth hv hH P a ha hT τ⁻¹ hn hb'
    (inverse_restriction_test P a τ hb) (rationalConjugate k K G τ g) r hg'

private def iteratedRestrictedChevalleyFamily (hS : IsSplitTorus S.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := TℓK) jℓK) :
    RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj S) GℓK := by
  let : Smooth (GℓK).X.hom := (Pℓ).pinning.isConnectedReductive.smooth
  exact torusRestrictedRootFunctionFamily (T := TℓK) (G := GℓK) (i := jℓK) (φ := (o).val)
    (hS.baseChange (algebraBaseMap ℓ K))
    (Pℓ).isSplitTorus_baseChange hE hOrigin aK

set_option maxHeartbeats 800000 in
include ha in
private theorem torusRestrictedChevalley_conjugate_value (hT : IsTorus (Tℓ).toGrp)
    [LocallyOfFiniteType (GℓK).X.hom]
    (hS : IsSplitTorus S.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs (T := TℓK) jℓK)
    (τ : K ≃ₐ[k] K) {c : characterLattice Tℓ} {n : ℕ}
    {b b' : characterLattice S} (hn : 0 < n)
    (hb : a ≫ c = n • b) (hb' : a ≫ ρℓ (σℓ τ) c = n • b')
    (g : rationalPoints G_K) :
    iteratedRestrictedChevalleyFamily (ℓ := ℓ) hv hH P a hS hE (bK b')
        (toIterated (rationalConjugate k K G τ g)) =
      iteratedRestrictedChevalleyFamily (ℓ := ℓ) hv hH P a hS hE (bK b) (toIterated g) := by
  have hbinv := inverse_restriction_test P a τ hb
  have hroot :
      bK b' ∈ relativeRoots (CommGroupScheme.groupHom aK ≫ jℓK) ↔
      bK b ∈ relativeRoots (CommGroupScheme.groupHom aK ≫ jℓK) :=
    ⟨iteratedRoot_restrict P a ha hT τ⁻¹ hn hb' hbinv,
      iteratedRoot_restrict P a ha hT τ hn hb hb'⟩
  let : Smooth (GℓK).X.hom := (Pℓ).pinning.isConnectedReductive.smooth
  unfold iteratedRestrictedChevalleyFamily
  exact restricted_value_eq (T := TℓK) (H := GℓK) (i := jℓK) (φ := (o).val)
    (hS.baseChange (algebraBaseMap ℓ K))
    (Pℓ).isSplitTorus_baseChange hE hOrigin aK hroot
    (transported_mem_depth_iff hv hH P a ha hT τ hn hb hb' g)

end Restriction

variable [LocallyOfFiniteType G.X.hom]
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a₀ : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha₀ : IsLargestSplitSubtorus a₀)
  (hCa : a₀ ≫ (GaloisCompatiblePinningData.baseChangeTower ℓ P).inclusion = C.i)
  (hjℓ : (torusCentralizer C.i).IsRepresentedBy (GaloisCompatiblePinningData.baseChangeTower ℓ P).inclusion)
  (hjcℓ : IsClosedSubgroup (GaloisCompatiblePinningData.baseChangeTower ℓ P).inclusion)

include hCa hjcℓ in
private theorem chevalleyPoint_factor_eq :
    (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ Tℓ) = Additive.ofMul a₀ := by
  let : IsClosedImmersion (Pℓ).inclusion.hom.hom.left := hjcℓ
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_mono (Pℓ).inclusion.hom.hom.left).mp
  exact congrArg (fun q => q.hom.hom.left)
    ((torusCentralizerFactor_comp C.i hjℓ).trans hCa.symm)

set_option maxHeartbeats 800000 in
private theorem iteratedOppositePairs : RelativeRoot.HasOppositeFactorPairs (T := TℓK) jℓK := by
  have hrank := rootRankOneFactorization K GℓK (Pℓ).pinning.isConnectedReductive TℓK jℓK
    ((Pℓ).isMaximalTorus_baseChange.isMaximalSplitTorus (Pℓ).isSplitTorus_baseChange)
  exact fun χ hχ x hx hx1 => (hrank χ hχ x hx hx1).1.exists

local notation "d" => (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ Tℓ)
local notation "ψ" => iteratedRestrictedChevalleyFamily (ℓ := ℓ) hv hH P d
  (And.left C.isMaximalSplitTorus.isSplitSubtorus) (iteratedOppositePairs (ℓ := ℓ) P)

set_option maxHeartbeats 800000 in
include hjcℓ in
private theorem chevalleyPoint_value_eq (b : characterLattice C.S) (g : rationalPoints Gℓ) :
    (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ).val b g =
      ψ (characterLattice.baseChange (algebraBaseMap ℓ K) C.S b) (rationalExtend ℓ K Gℓ g) := by
  rw [IntegerValuationBuildingData.chevalleyPoint_val]
  unfold IntegerValuationBuildingData.chevalleyRootFunctionFamily
    torusFieldRestrictedRootFunctionFamily
  rw [RootFunctionFamily.fieldRestrict_apply]
  rfl

set_option maxHeartbeats 150000 in
private theorem fieldEmbeddingSectionHom_toIterated (g : rationalPoints Gℓ) :
    toIterated (fieldEmbeddingSectionHom k ℓ K G g) = rationalExtend ℓ K Gℓ g := by
  rw [Iso.symm_hom]
  exact rationalPoints_map_inv_eq_of_hom_eq (towerBaseChangeIso k ℓ K G)
    (rationalPoints_map_towerBaseChangeIso_rationalExtend k ℓ K G g)

set_option maxHeartbeats 800000 in
include ha₀ hCa in
/-- The unadjusted relative Chevalley point of the restricted pinning is invariant under
simultaneous transport of the rational point and any eligible restriction of a character. -/
theorem chevalleyPoint_baseChangeTower_conjugate_value (τ : K ≃ₐ[k] K)
    {c : characterLattice Tℓ} {n : ℕ} {b b' : characterLattice C.S} (hn : 0 < n)
    (hb : characterLattice.comapHom a₀ c = n • b)
    (hb' : characterLattice.comapHom a₀ (ρℓ (σℓ τ) c) = n • b')
    (g : rationalPoints Gℓ) :
    (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ).val b'
        (rationalConjugate k ℓ G (σℓ τ) g) =
      (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ).val b g := by
  let : IsAffineHom (Tℓ).X.hom := hjcℓ.isAffineHom
  let : LocallyOfFiniteType (Tℓ).X.hom := hjcℓ.locallyOfFiniteType
  let : LocallyOfFiniteType (Gℓ).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k ℓ))
    infer_instance
  let : LocallyOfFiniteType (GℓK).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd (Gℓ).X.hom (algebraBaseMap ℓ K))
    infer_instance
  have hT : IsTorus (Tℓ).toGrp := IsTorus.of_baseChange (K := K)
    (T := (Tℓ).toGrp) (Pℓ).isSplitTorus_baseChange.isTorus
  have hd : d = Additive.ofMul a₀ := chevalleyPoint_factor_eq hv hH P C a₀ hCa hjℓ hjcℓ
  have hLargest : IsLargestSplitSubtorus (CommGroupScheme.groupHom d) := hd.symm ▸ ha₀
  have hb₁ : d ≫ c = n • b := (congrArg (fun z => z ≫ c) hd).trans hb
  have hb₂ : d ≫ ρℓ (σℓ τ) c = n • b' :=
    (congrArg (fun z => z ≫ ρℓ (σℓ τ) c) hd).trans hb'
  have hconj := fieldEmbeddingSectionHom_conjugate k ℓ K G (σℓ τ) τ
    (fun x => (τ.restrictNormal_commutes ℓ x).symm) g
  rw [chevalleyPoint_value_eq hv hH P C hjℓ hjcℓ,
    chevalleyPoint_value_eq hv hH P C hjℓ hjcℓ,
    ← fieldEmbeddingSectionHom_toIterated (rationalConjugate k ℓ G (σℓ τ) g),
    ← fieldEmbeddingSectionHom_toIterated g, hconj]
  exact torusRestrictedChevalley_conjugate_value hv hH P d hLargest hT
    C.isMaximalSplitTorus.isSplitSubtorus.1 (iteratedOppositePairs (ℓ := ℓ) P)
    τ hn hb₁ hb₂ (fieldEmbeddingSectionHom k ℓ K G g)

end Langlands.Geometry.Building
