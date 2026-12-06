import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.ApartmentZeroRootValue
import Langlands.Geometry.Building.QuasiSplitApartmentOpposite
import Langlands.Geometry.Building.CrossTorusFunctions
import Langlands.GroupScheme.Rational.OrthogonalOrbitDescent
import Langlands.GroupScheme.Rational.SimpleRootFiberProducts
import Langlands.GroupScheme.Rational.CompatiblePinningRestriction
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.RelativeRootMultiples

/-! # Zero root values at the restrictions of simple roots of a compatible pinning -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits Langlands.FieldTheory

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "G_K" => baseChanged k K G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

private instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance : Mono (j_K).hom.hom.left := by
  let : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
  infer_instance

private instance instReducedPinning' : P.pinning.rootDatum.IsReduced := P.pinning.isReduced

section OrbitValue

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} (t : S ⟶ P.torus)

local notation "t_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) t

include hv in
/-- **The value of an orbit product of unit root points.** Let `O` be the set of all simple
roots of the pinning restricting to `a_K`, pairwise orthogonal, and suppose no root restricts
to a higher multiple of `a_K`. The restriction of the split Chevalley origin takes the value
zero at the product of the pinning root points `x_β(1)`, `β ∈ O`. -/
theorem torusRestricted_orbitXp_one_eq_zero [Smooth ((GroupScheme.baseChange b).obj G).X.hom]
    (hE : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K)
    (hSK : IsSplitTorus ((CommGroupScheme.baseChange b).obj S).toGrp)
    (a : characterLattice S)
    (O : Set P.pinning.base.support) [Fintype O]
    (hO : ∀ β ∈ O, ∀ β' ∈ O, β ≠ β' → P.pinning.rootDatum.IsOrthogonal β β')
    (hOmem : ∀ β ∈ O,
      P.restrictMap t ≫ P.pinning.rootDatum.root β = characterLattice.baseChange b S a)
    (hfiber : ∀ r : P.pinning.rootIndex,
      P.restrictMap t ≫ P.pinning.rootDatum.root r = characterLattice.baseChange b S a →
        ∃ β ∈ O, (β : P.pinning.rootIndex) = r)
    (hne : O.Nonempty)
    (haK : characterLattice.baseChange b S a ∈
      relativeRoots (CommGroupScheme.groupHom t_K ≫ j_K))
    (hhighK : ∀ χ ∈ relativeRoots (T := T_K) j_K, ∀ n : ℕ, 2 ≤ n →
      t_K ≫ χ ≠ n • characterLattice.baseChange b S a) :
    torusRestrictedRootFunctionFamily (S := (CommGroupScheme.baseChange b).obj S) (T := T_K)
      hSK P.isSplitTorus_baseChange hE (henselianSplitChevalleyOrigin hv hH P).isValuation t_K
      (characterLattice.baseChange b S a)
      (SplitPinning.orbitXp k K P.pinning P.rootMaps O hO (fun _ => 1)) = 0 := by
  classical
  let e : O ≃ Fin (Fintype.card O) := Fintype.equivFin O
  rw [SplitPinning.orbitXp_eq_prod_ofFn k K P.pinning P.rootMaps O hO e]
  let A : Fin (Fintype.card O) → characterLattice T_K := fun r =>
    characterLattice.congr P.torusIso (P.pinning.rootDatum.root (e.symm r : P.pinning.rootIndex))
  have hsq : P.pinning.inclusion ≫ (Iso.refl G_K).hom =
      CommGroupScheme.groupHom P.torusIso.hom ≫ j_K := by
    rw [Iso.refl_hom, Category.comp_id, P.inclusion_eq]
  have hmemA : ∀ r, (SplitPinning.rankData P.rootMaps (e.symm r)).xp 1 ∈
      rootGroupPoints j_K (A r) := by
    intro r
    have h := (rootGroupPoints_transport_iff P.torusIso (Iso.refl G_K) hsq
      (P.pinning.rootDatum.root (e.symm r : P.pinning.rootIndex))
      ((P.rootMaps (e.symm r)).toRootParametrization.rationalPoint 1)).mpr
      ((P.rootMaps (e.symm r)).toRootParametrization.rationalPoint_mem 1)
    have hg : rationalPoints.map (Iso.refl G_K).hom
        ((P.rootMaps (e.symm r)).toRootParametrization.rationalPoint 1) =
        (P.rootMaps (e.symm r)).toRootParametrization.rationalPoint 1 := by
      rw [rationalPoints.map_apply, Iso.refl_hom]
      exact Category.comp_id _
    rw [hg] at h
    rw [SplitPinning.rankData_xp]
    exact h
  let Xc : ∀ r, (RelativeRoot.subgroup j_K (A r)).carrier (Over.mk (𝟙 _)) := fun r =>
    ⟨(SplitPinning.rankData P.rootMaps (e.symm r)).xp 1, hmemA r⟩
  have hcardpos : 0 < Fintype.card O := by
    obtain ⟨β, hβ⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨⟨β, hβ⟩⟩
  have hinj : Function.Injective A := by
    intro r r' h
    have h1 := (characterLattice.congr P.torusIso).injective h
    have h2' := P.pinning.rootDatum.root.injective h1
    exact e.symm.injective (Subtype.ext (Subtype.ext h2'))
  have hrange : Set.range A = {χ | χ ∈ relativeRoots (T := T_K) j_K ∧
      t_K ≫ χ = characterLattice.baseChange b S a} := by
    ext χ
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨?_, ?_⟩
      · have := P.transportedRoot_mem_roots (e.symm r : P.pinning.rootIndex)
        rwa [P.transportedRootDatum_root] at this
      · have h := hOmem _ (e.symm r).2
        rw [P.restrictMap_comp_root, P.transportedRootDatum_root] at h
        exact h
    · rintro ⟨hχ, hres⟩
      have hχ' : χ ∈ Set.range P.transportedRootDatum.root := by
        rw [P.transportedRootDatum_isRootDatum.2.1]
        exact hχ
      obtain ⟨r, rfl⟩ := hχ'
      have hr : P.restrictMap t ≫ P.pinning.rootDatum.root r =
          characterLattice.baseChange b S a := by
        rw [P.restrictMap_comp_root]
        exact hres
      obtain ⟨β, hβO, hβr⟩ := hfiber r hr
      refine ⟨e ⟨β, hβO⟩, ?_⟩
      change characterLattice.congr P.torusIso (P.pinning.rootDatum.root
        ((e.symm (e ⟨β, hβO⟩) : P.pinning.base.support) : P.pinning.rootIndex)) = _
      rw [Equiv.symm_apply_apply, P.transportedRootDatum_root, ← hβr]
  have hvals : ∀ r, (henselianSplitChevalleyOrigin hv hH P).val (A r) (Xc r).val =
      ((0 : ℝ) : WithTop ℝ) := by
    intro r
    change (henselianSplitChevalleyOrigin hv hH P).val
        (characterLattice.congr P.torusIso (P.pinning.rootDatum.root (e.symm r : P.pinning.rootIndex)))
        ((SplitPinning.rankData P.rootMaps (e.symm r)).xp 1) = _
    rw [SplitPinning.rankData_xp]
    unfold henselianSplitChevalleyOrigin
    rw [GaloisCompatiblePinningData.chevalleyOrigin_value,
      SplitPinning.chevalleyApartmentOrigin_normalizedRootValue, AddValuation.map_one,
      WithTop.coe_zero]
  have key := torusRestrictedRootFunctionFamily_eq_of_coordinates hSK P.isSplitTorus_baseChange hE
    (henselianSplitChevalleyOrigin hv hH P).isValuation t_K haK hhighK hcardpos A hinj hrange Xc 0
    hvals
  rw [WithTop.coe_zero] at key
  exact key

end OrbitValue

namespace IntegerValuationBuildingData

variable [FiniteDimensional k K] (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s

set_option maxHeartbeats 1000000 in
include hv in
/-- **Zero values at simple roots of type R1.** Let `α₀` be a simple root of the pinning
restricting to the relative root `a`, and suppose `2a` is not a relative root. The product of
the pinning root points `x_β(1)` over the simple roots `β` restricting to `a` is fixed by the
Galois group. It descends to a rational point of `U_a(k)` of value zero at the Chevalley
point. -/
theorem hasZeroRootValue_chevalleyPoint_of_simple_of_two_not_mem
    (α₀ : P.pinning.base.support) (a : characterLattice B.S)
    (hα₀ : P.restrictMap s ≫ P.pinning.rootDatum.root α₀ = characterLattice.baseChange b B.S a)
    (h2 : 2 • a ∉ relativeRoots B.i) :
    B.apartment.HasZeroRootValue (B.chevalleyPoint hv hH P hj hjc) a := by
  classical
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  let : Module.IsTorsionFree ℤ (characterLattice P.pinning.torus) :=
    (LinearMap.IsPerfPair.bijective_left P.pinning.rootDatum.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul P.pinning.rootDatum.toLinearMap r x)
  have hS : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hT : IsSplitTorus (T_K).toGrp := P.isSplitTorus_baseChange
  have hf : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hj
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by rw [hf]; exact hj
  have hR : HasRelativeRootSystem B.i :=
    relativeRootSystem k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  have hinjK := (characterLattice.baseChangeEquiv b B.S hS).injective
  -- every pinned root restricts to a relative root
  have hrestrict : ∀ r : P.pinning.rootIndex, ∃ c : characterLattice B.S, c ∈ relativeRoots B.i ∧
      P.restrictMap s ≫ P.pinning.rootDatum.root r = characterLattice.baseChange b B.S c := by
    intro r
    obtain ⟨c, hc, hcr⟩ := P.exists_relativeRoot_restrict s hS hT hcent r
    exact ⟨c, hf ▸ hc, hcr⟩
  have ha : a ∈ relativeRoots B.i := by
    obtain ⟨c, hc, hcr⟩ := hrestrict α₀
    have : c = a := hinjK (by
      rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply, ← hcr,
        hα₀])
    exact this ▸ hc
  have ha0 : a ≠ 0 := ha.1
  have haK0 : characterLattice.baseChange b B.S a ≠ 0 := by
    intro h
    apply ha0
    apply (characterLattice.baseChangeEquiv b B.S hS).map_eq_zero_iff.mp
    rw [characterLattice.baseChangeEquiv_apply, h]
  -- the simple roots over `a`
  let O : Set P.pinning.base.support :=
    {β | P.restrictMap s ≫ P.pinning.rootDatum.root β = characterLattice.baseChange b B.S a}
  let : Fintype O := Fintype.ofFinite _
  have hOs : ∀ (σ : K ≃ₐ[k] K) (β : P.pinning.base.support), β ∈ O ↔ P.action σ β ∈ O := by
    intro σ β
    change _ = _ ↔ _ = _
    rw [P.restrictMap_comp_root_action s hS σ β]
  have hO : ∀ β ∈ O, ∀ β' ∈ O, β ≠ β' → P.pinning.rootDatum.IsOrthogonal β β' := by
    intro β hβ β' hβ' hne
    have hne' : (β : P.pinning.rootIndex) ≠ β' := fun h => hne (Subtype.ext h)
    have hle : P.pinning.rootDatum.pairingIn ℤ β β' ≤ 0 :=
      P.pinning.base.pairingIn_le_zero_of_ne hne' β.2 β'.2
    have hzero : P.pinning.rootDatum.pairing β β' = 0 := by
      by_contra hnz
      have hlt : P.pinning.rootDatum.pairingIn ℤ β β' < 0 := by
        rcases lt_or_eq_of_le hle with h | h
        · exact h
        · exfalso
          apply hnz
          rw [← P.pinning.rootDatum.algebraMap_pairingIn ℤ, h, map_zero]
      have hneg : P.pinning.rootDatum.root β ≠ -P.pinning.rootDatum.root β' := by
        intro h
        have h1 := hβ
        have h2' := hβ'
        change P.restrictMap s ≫ _ = _ at h1 h2'
        rw [h, Preadditive.comp_neg, h2'] at h1
        have h2a : characterLattice.baseChange b B.S (2 • a) = 0 := by
          rw [map_nsmul, two_nsmul]
          nth_rewrite 1 [← h1]
          exact neg_add_cancel _
        apply hS.nsmul_ne_zero ha0 (by norm_num : 2 ≠ 0)
        apply (characterLattice.baseChangeEquiv b B.S hS).map_eq_zero_iff.mp
        rw [characterLattice.baseChangeEquiv_apply, h2a]
      obtain ⟨m, hm⟩ := P.pinning.rootDatum.root_add_root_mem_of_pairingIn_neg hlt hneg
      obtain ⟨c, hc, hcr⟩ := hrestrict m
      apply h2
      have hc2 : c = 2 • a := hinjK (by
        rw [characterLattice.baseChangeEquiv_apply, characterLattice.baseChangeEquiv_apply,
          ← hcr, hm, Preadditive.comp_add, map_nsmul]
        change P.restrictMap s ≫ _ + P.restrictMap s ≫ _ = _
        rw [hβ, hβ', two_nsmul])
      exact hc2 ▸ hc
    exact ⟨hzero, (P.pinning.rootDatum.pairing_eq_zero_iff').mp hzero⟩
  -- the Galois-fixed orbit product of the points `x_β(1)`
  let c : P.pinning.base.support → K := fun _ => 1
  have hc : SplitPinning.IsGaloisEquivariant k K P.pinning P.action c := fun σ _ => (map_one σ).symm
  set gK := SplitPinning.orbitXp k K P.pinning P.rootMaps O hO c with hgK
  have hfix : ∀ σ : K ≃ₐ[k] K, rationalConjugate k K G σ gK = gK := fun σ =>
    SplitPinning.orbitXp_rationalConjugate k K P.pinning P.rootMaps P.rootMaps_compatible O hOs hO
      hc σ
  have hmemK := SplitPinning.orbitXp_mem_rootGroupPoints k K (CommGroupScheme.groupHom s ≫
    P.inclusion) P.pinning P.rootMaps O hO (P.restrictMap s)
    (P.groupHom_restrictMap_comp_inclusion s) a (fun β hβ => hβ) c
  obtain ⟨X, hX, hXe⟩ := exists_mem_rootGroupPoints_of_fixed k K
    (CommGroupScheme.groupHom s ≫ P.inclusion) hS a ha0 hfix hmemK
  have hXB : X ∈ rootGroupPoints B.i a := by
    have key : ∀ {i i' : B.S.toGrp ⟶ G}, i = i' → ∀ {g : rationalPoints G},
        g ∈ rootGroupPoints i a → g ∈ rootGroupPoints i' a := by
      intro i i' h g hg
      subst h
      exact hg
    exact key hf hX
  refine ⟨X, hXB, ?_⟩
  -- the value at the Chevalley point
  have hE : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
    have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_K j_K
      (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  have hval : (B.chevalleyPoint hv hH P hj hjc).val a X =
      torusFieldRestrictedRootFunctionFamily (G := G) (T := T_K) (j := j_K) hS hT hE
        (henselianSplitChevalleyOrigin hv hH P).isValuation s_K a X := rfl
  rw [hval, torusFieldRestrictedRootFunctionFamily, RootFunctionFamily.fieldRestrict_apply, hXe]
  have hhigh : RelativeRoot.HasNoHigherRoots (CommGroupScheme.groupHom s ≫ P.inclusion) a := by
    rw [hf]
    intro n hn hmem
    rcases hR.eq_one_or_two_of_nsmul_mem ha hmem with h | h
    · omega
    · exact h2 (h ▸ hmem)
  have hSK : IsSplitTorus ((CommGroupScheme.baseChange b).obj B.S).toGrp := hS.baseChange b
  have hfactor : CommGroupScheme.groupHom s_K ≫ j_K =
      (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [Functor.map_comp]
    rfl
  have haK : characterLattice.baseChange b B.S a ∈
      relativeRoots (CommGroupScheme.groupHom s_K ≫ j_K) := by
    rw [hfactor]
    exact (mem_roots_baseChange_iff (K := K) G B.S hS _ a).mpr (by rw [hf]; exact ha)
  have hhighK : ∀ χ ∈ relativeRoots (T := T_K) j_K, ∀ n : ℕ, 2 ≤ n →
      s_K ≫ χ ≠ n • characterLattice.baseChange b B.S a := by
    intro χ hχ n hn h
    apply hhigh n hn
    have hmem : n • characterLattice.baseChange b B.S a ∈
        roots (T := (CommGroupScheme.baseChange b).obj B.S) (CommGroupScheme.groupHom s_K ≫ j_K) :=
      (mem_roots_comp_iff (T := T_K) (T' := (CommGroupScheme.baseChange b).obj B.S) hT hSK s_K
        j_K _).mpr ⟨hSK.nsmul_ne_zero haK0 (by omega), χ, hχ, h⟩
    rw [hfactor, ← map_nsmul] at hmem
    exact (mem_roots_baseChange_iff (K := K) G B.S hS _ (n • a)).mp hmem
  have hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    rw [hf]; exact B.isMaximalSplitTorus
  have hfiber : ∀ r : P.pinning.rootIndex,
      P.restrictMap s ≫ P.pinning.rootDatum.root r = characterLattice.baseChange b B.S a →
        ∃ β ∈ O, (β : P.pinning.rootIndex) = r := by
    intro r hr
    have hr' : P.restrictMap s ≫ P.pinning.rootDatum.root r =
        P.restrictMap s ≫ P.pinning.rootDatum.root (α₀ : P.pinning.rootIndex) := by
      rw [hr, hα₀]
    obtain ⟨σ, hσ⟩ := P.exists_action_eq_of_restrict_eq s hS hT hmax hjc hcent hr'
    exact ⟨P.action σ α₀, (hOs σ α₀).mp hα₀, hσ.symm⟩
  let : Smooth ((GroupScheme.baseChange b).obj G).X.hom := P.pinning.isConnectedReductive.smooth
  exact torusRestricted_orbitXp_one_eq_zero hv hH P s hE hSK a O hO (fun β hβ => hβ) hfiber
    ⟨α₀, hα₀⟩ haK hhighK

end IntegerValuationBuildingData

end Langlands.Geometry.Building
