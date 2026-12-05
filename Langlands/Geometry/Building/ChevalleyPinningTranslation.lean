import Langlands.Geometry.Building.Admissible.ScalarExtensionChevalleyParity
import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.UnramifiedAffineRootRestrictionReduction
import Langlands.Geometry.Building.UnramifiedApartmentDescentTorsor
import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.GroupScheme.Rational.RootGaloisOrbits

/-! # Translation between Chevalley points of compatible pinnings -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory
open Langlands.Geometry.Building

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local notation "bK" => algebraBaseMap k K
local notation "G_K" => baseChanged k K G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange bK) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange bK) P.inclusion

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom bK)
  infer_instance

/-- A simple root of a compatible pinning as an actual root of the descended torus over
the splitting field. -/
def simpleRoot (t : P.pinning.base.support) : roots (T := T_K) (G := G_K) j_K :=
  ⟨characterLattice.congr P.torusIso (P.pinning.rootDatum.root t), by
    rw [← (ChevalleyOrigin.isRootDatumOf_transport P).2.1]
    exact Set.mem_range_self t.val⟩

private theorem conjugate_simpleRootPoint_of_fixed
    (t : P.pinning.base.support) (σ : K ≃ₐ[k] K)
    (hσ : characterLattice.galoisRepresentation k K P.torus σ (P.simpleRoot t).val =
      (P.simpleRoot t).val) (c : K) :
    rationalConjugate k K G σ ((P.rootMaps t).toRootParametrization.rationalPoint c) =
      (P.rootMaps t).toRootParametrization.rationalPoint (σ c) := by
  have hr := P.action_root σ t
  change characterLattice.congr P.torusIso (P.pinning.rootDatum.root (P.action σ t)) =
    characterLattice.galoisRepresentation k K P.torus σ (P.simpleRoot t).val at hr
  rw [hσ] at hr
  have heq : P.action σ t = t := Subtype.ext (P.pinning.rootDatum.root.injective
    ((characterLattice.congr P.torusIso).injective hr))
  exact (SplitPinning.RootMapsGaloisCompatible.rationalPoint k K P.rootMaps_compatible σ t c).trans
    (congrArg (fun t => (P.rootMaps t).toRootParametrization.rationalPoint (σ c)) heq)

variable [IsGalois k K] {v : Valuation k (WithZero (Multiplicative ℤ))}
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)

set_option maxHeartbeats 600000 in
/-- A simple-root coordinate of the pinning has its field value at the upper henselian
Chevalley point. -/
theorem henselianSplitChevalleyOrigin_simpleRoot (t : P.pinning.base.support) (c : K) :
    (henselianSplitChevalleyOrigin hv hH P).val (P.simpleRoot t).val
      ((P.rootMaps t).toRootParametrization.rationalPoint c) =
    henselianSeparableAddValuation v hH K c := by
  let w := henselianSeparableAddValuation v hH K
  let order := fun x : Kˣ => (henselianUnitsOrder v hH K x).toAdd
  let horder := henselianUnitsOrder_coe v hH K
  let hvalues := three_le_encard_range_henselianSeparableAddValuation v hH K hv
  exact (P.chevalleyOrigin_value P.pinning.chevalleyGroup w order horder hvalues _ _).trans
    (P.pinning.chevalleyApartmentOrigin_normalizedRootValue P.pinning.chevalleyGroup
      w order horder hvalues t (P.rootMaps t) c)

variable [FiniteDimensional k K] (B : IntegerValuationBuildingData v G)

set_option maxHeartbeats 1600000 in
/-- Two pinnings of the same centralizer give points related by a real cocharacter
translation. In the restriction of a common simple root, the translation belongs to
that root field's value lattice. -/
theorem exists_chevalleyPoint_vadd_and_mem_valueLattice
    (Q : GaloisCompatiblePinningData k K G)
    (hT : Q.torus = P.torus)
    (hI : (hT ▸ Q.inclusion : P.torus.toGrp ⟶ G) = P.inclusion)
    (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjQ : (torusCentralizer B.i).IsRepresentedBy Q.inclusion)
    (hjcP : IsClosedSubgroup P.inclusion) (hjcQ : IsClosedSubgroup Q.inclusion)
    (t : P.pinning.base.support) (u : Q.pinning.base.support)
    (heq : (hT ▸ (Q.simpleRoot u).val : characterLattice T_K) = (P.simpleRoot t).val)
    (a : characterLattice B.S)
    (ha : (CommGroupScheme.baseChange bK).map
        (Additive.ofMul (torusCentralizerFactor B.i hjP) : B.S ⟶ P.torus) ≫
        (P.simpleRoot t).val = characterLattice.baseChange bK B.S a) :
    ∃ w : V B.S, B.chevalleyPoint hv hH Q hjQ hjcQ =
      (rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hjP hjcP ∧
      eval B.S a w ∈ valueLattice (henselianValueStep hv hH
        (rootOrbitField k K P.inclusion (P.simpleRoot t))) := by
  rcases P with ⟨p, T, j, ep, hep, ap, hap, hvp, xp, hxp⟩
  rcases Q with ⟨q, T', j', eq, heq', aq, haq, hvq, xq, hxq⟩
  change T' = T at hT
  subst T'
  change j' = j at hI
  subst j'
  let P : GaloisCompatiblePinningData k K G := ⟨p, T, j, ep, hep, ap, hap, hvp, xp, hxp⟩
  let Q : GaloisCompatiblePinningData k K G := ⟨q, T, j, eq, heq', aq, haq, hvq, xq, hxq⟩
  let TK := (CommGroupScheme.baseChange bK).obj T
  let jK : TK.toGrp ⟶ G_K := (GroupScheme.baseChange bK).map P.inclusion
  let e : B.S ⟶ T := Additive.ofMul (torusCentralizerFactor B.i hjP)
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom T.toGrp.X.hom := hjcP.isAffineHom
  let : LocallyOfFiniteType T.toGrp.X.hom := hjcP.locallyOfFiniteType
  have hsplit := P.isSplitTorus_baseChange
  let : Mono jK.hom.hom.left := P.isMaximalTorus_baseChange.2.1.mono
  let : Finite (relativeRoots (T := TK) jK) := (hsplit.finite_relativeRoots jK).to_subtype
  have hS := B.isMaximalSplitTorus.1.1
  have hTorus : IsTorus T.toGrp := ⟨K, inferInstance, inferInstance, hsplit⟩
  have hcomp : IsMaximalSplitTorus (CommGroupScheme.groupHom e ≫ j) :=
    (torusCentralizerFactor_comp B.i hjP).symm ▸ B.isMaximalSplitTorus
  have hlargest := (hcomp.of_comp hjcP).isLargestSplitSubtorus
  let x := henselianSplitChevalleyOrigin hv hH P
  let y := henselianSplitChevalleyOrigin hv hH Q
  let order := fun z : Kˣ => (henselianUnitsOrder v hH K z).toAdd
  have hadd (s t : Kˣ) : order (s * t) = order s + order t := by
    simp only [order, map_mul]
    rfl
  have hA : henselianChevalleyApartment hv hH Q = henselianChevalleyApartment hv hH P :=
    KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus P.pinning.isConnectedReductive
      hsplit P.isMaximalTorus_baseChange hadd _ _
  let y' : (henselianChevalleyApartment hv hH P).Apartment := ⟨y.val, hA ▸ y.mem⟩
  obtain ⟨w, hw⟩ := (henselianChevalleyApartment hv hH P).exists_descent_vadd_of_galoisFixed
    hS hlargest hTorus x y' (galoisAction_henselianSplitChevalleyOrigin hv hH P)
    (galoisAction_henselianSplitChevalleyOrigin hv hH Q)
  change y.val = descentCocharacterMap k K e hS w +ᵥ x.val at hw
  change (Q.simpleRoot u).val = (P.simpleRoot t).val at heq
  have hpair : RelativeRoot.HasOppositeFactorPairs jK := by
    have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive TK jK
      (P.isMaximalTorus_baseChange.isMaximalSplitTorus hsplit)
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  refine ⟨w, ?_, ?_⟩
  · have hshift := torusFieldRestricted_eq_vadd_of_eq_descent_vadd
      hS hsplit hpair x.isValuation y'.isValuation w hw
    apply KPApartmentData.Apartment.ext
    exact hshift.trans (KPApartmentData.val_mk_vadd (D := B.apartment) w
      (B.chevalleyPoint hv hH P hjP hjcP)).symm
  let g := (P.rootMaps t).toRootParametrization.rationalPoint 1
  have hg : g ∈ rootGroupPoints jK (Q.simpleRoot u).val := by
    rw [heq]
    exact ChevalleyOrigin.rootMap_mem P t 1
  obtain ⟨c, hc⟩ := ChevalleyOrigin.exists_rootMap_eq Q u hg
  have hc' : c ∈ rootOrbitField k K P.inclusion (P.simpleRoot t) := by
    rw [mem_rootOrbitField_iff]
    intro σ hσ
    have hgσ : rationalConjugate k K G σ g = g := by
      change rationalConjugate k K G σ ((P.rootMaps t).toRootParametrization.rationalPoint 1) = _
      rw [P.conjugate_simpleRootPoint_of_fixed t σ hσ, map_one]
    have hσ' : characterLattice.galoisRepresentation k K T σ (Q.simpleRoot u).val =
        (Q.simpleRoot u).val := by rwa [heq]
    have he := (Q.conjugate_simpleRootPoint_of_fixed u σ hσ' c).symm.trans
      ((congrArg (rationalConjugate k K G σ) hc).trans (hgσ.trans hc.symm))
    exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.injective
      ((Q.rootMaps u).toRootParametrization.point_injective _ he)
  have hx : x.val (P.simpleRoot t).val g = 0 :=
    (P.henselianSplitChevalleyOrigin_simpleRoot hv hH t 1).trans (AddValuation.map_one _)
  have hy : y.val (P.simpleRoot t).val g = henselianSeparableAddValuation v hH K c := by
    rw [← heq, ← hc]
    exact Q.henselianSplitChevalleyOrigin_simpleRoot hv hH u c
  have hs : y.val (P.simpleRoot t).val g = (eval B.S a w : WithTop ℝ) := by
    rw [hw, RootFunctionFamily.vadd_apply, hx, zero_add,
      eval_descentCocharacterMap_of_comp_eq hS e (P.simpleRoot t).val a ha]
  rw [← (henselianValueStep_spec hv hH _).2]
  refine ⟨⟨c, hc'⟩, ?_⟩
  rw [← henselianSeparableAddValuation_algHom v hH K (rootOrbitField k K P.inclusion
    (P.simpleRoot t)).val]
  exact hy.symm.trans hs

end Langlands.GroupScheme.GaloisCompatiblePinningData
