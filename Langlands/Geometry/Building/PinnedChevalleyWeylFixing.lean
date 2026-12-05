import Langlands.Geometry.Building.PinnedChevalleyApartment
import Langlands.Geometry.Building.IntegerOmegaApartmentRigidity
import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.Admissible.ScalarExtension.FixedRestriction
import Langlands.GroupScheme.Rational.AdjacentSimpleRootSpecialLinearProof
import Langlands.GroupScheme.Rational.PartnerOrbitRootProducts

/-! # Weyl representatives fixing the pinned Chevalley origin -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Geometry.Building Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.GroupScheme.SplitPinning

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
private local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
private local instance : p.rootDatum.IsReduced := p.isReduced

variable {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup k)

private local instance : IsAffineHom M.H.X.hom := M.affine
private local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
private local instance : Smooth M.H.X.hom := M.smooth
private local instance : Mono M.t.hom.hom.left := M.isMaximalTorus.2.1.mono

variable (ω : AddValuation k (WithTop ℝ)) (order : kˣ → ℝ)
  (horder : ∀ t : kˣ, ω (t : k) = ((order t : ℝ) : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard)

/-- The pinned rank-one Weyl representative fixes the Chevalley origin. -/
theorem rootWeyl_smul_chevalleyApartmentOrigin
    (x : p.NormalizedSimpleRootParametrizations) (a : p.base.support) :
    rootWeyl x a • p.chevalleyApartmentOrigin M ω order horder hvalues =
      p.chevalleyApartmentOrigin M ω order horder hvalues := by
  have hzero : (p.chevalleyApartmentOrigin M ω order horder hvalues).val
      (p.rootDatum.root a.val) (x a).unitPoint = 0 := by
    exact (p.chevalleyApartmentOrigin_normalizedRootValue M ω order horder hvalues
      a (x a) 1).trans (ω.map_one)
  have hfix := (p.chevalleyApartment M ω order horder hvalues).oppositeFactorPair_smul_eq_self
    p.isConnectedReductive (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus)
    (α := ⟨p.rootDatum.root a.val, p.root_mem_relativeRoots a.val⟩)
    (x a).unitPoint_mem (x a).unitPoint_ne_one (x a).isOppositeFactorPair_unitPoint
    (p.chevalleyApartmentOrigin M ω order horder hvalues) hzero
  have heq : (rootWeyl x a)⁻¹ =
      ⟨(x a).negPoint (-1) * (x a).unitPoint * (x a).negPoint (-1),
        (x a).isOppositeFactorPair_unitPoint.2.2⟩ := by
    apply Subtype.ext
    rw [Subgroup.coe_inv, coe_rootWeyl, rootSL2_weylMatrix_inv]
  rw [← heq] at hfix
  simpa only [smul_inv_smul] using (congrArg (rootWeyl x a • ·) hfix).symm

local notation "o" => p.chevalleyApartmentOrigin M ω order horder hvalues

/-- The ambient rational points that normalize the pinned torus and fix the
Chevalley origin. -/
def chevalleyOriginStabilizer : Subgroup (rationalPoints G) :=
  (MulAction.stabilizer (normalizerPoints p.inclusion) o).map (normalizerPoints p.inclusion).subtype

local notation "H" => p.chevalleyOriginStabilizer M ω order horder hvalues

variable (hAdj : AdjacentSimpleRootSpecialLinearStatement.{u})
  (x : p.NormalizedSimpleRootParametrizations)

private theorem pairSL3_gramSL3_mem_stabilizer {a b : p.base.support}
    (hab : p.rootDatum.pairing a b = -1) (hba : p.rootDatum.pairing b a = -1) :
    pairSL3 hAdj x a b gramSL3 ∈ H := by
  refine ⟨rootWeyl x a * rootWeyl x b * rootWeyl x a, ?_, ?_⟩
  · change (rootWeyl x a * rootWeyl x b * rootWeyl x a) • o = o
    simp only [mul_smul, p.rootWeyl_smul_chevalleyApartmentOrigin M ω order horder hvalues]
  · rw [gramSL3_eq, map_mul (pairSL3 hAdj x a b), map_mul (pairSL3 hAdj x a b),
      pairSL3_left hAdj x hab hba, pairSL3_right hAdj x hab hba]
    rfl

/-- The product of the antidiagonal Weyl representatives of the partner pairs is
represented by a normalizer point fixing the pinned Chevalley origin. -/
theorem PartnerData.exists_pairOrbitSL3_gramSL3_smul_chevalleyApartmentOrigin
    {O : Set p.base.support} (D : PartnerData O) :
    ∃ n : normalizerPoints p.inclusion,
      n • o = o ∧ (n : rationalPoints G) = D.pairOrbitSL3 hAdj x (fun _ => gramSL3) := by
  change D.pairOrbitSL3 hAdj x (fun _ => gramSL3) ∈ H
  rw [pairOrbitSL3_apply]
  apply Subgroup.noncommProd_mem
  intro r _
  obtain ⟨hab, hba⟩ := D.pairing _ (D.mem_of_mem_orientation r.2)
  exact p.pairSL3_gramSL3_mem_stabilizer M ω order horder hvalues hAdj x hab hba

end Langlands.GroupScheme.SplitPinning

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "G_K" => baseChanged k K G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance
local instance : Mono P.pinning.inclusion.hom.hom.left := P.pinning.isMaximalTorus.2.1.mono
private local instance : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono
local instance : Module.Finite ℤ (characterLattice P.pinning.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite P.pinning.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice P.pinning.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite P.pinning.isSplitTorus).1
local instance : P.pinning.rootDatum.IsReduced := P.pinning.isReduced

variable {C : ChevalleyData P.pinning.rootDatum P.pinning.base} (M : C.ChevGroup K)
  (ω : AddValuation K (WithTop ℝ)) (order : Kˣ → ℝ)
  (horder : ∀ t : Kˣ, ω (t : K) = ((order t : ℝ) : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard)

private local instance : IsAffineHom M.H.X.hom := M.affine
private local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
private local instance : Smooth M.H.X.hom := M.smooth
private local instance : Mono M.t.hom.hom.left := M.isMaximalTorus.2.1.mono

/-- Transport from the pinned torus to the base-changed torus preserves fixation
of the Chevalley origin by a given ambient group point. -/
theorem chevalleyOrigin_smul_eq_of_pinning
    (n : normalizerPoints P.pinning.inclusion) (nK : normalizerPoints (T := T_K) j_K)
    (hn : (n : rationalPoints G_K) = (nK : rationalPoints G_K))
    (hfix : n • P.pinning.chevalleyApartmentOrigin M ω order horder hvalues =
      P.pinning.chevalleyApartmentOrigin M ω order horder hvalues) :
    nK • (P.chevalleyOrigin M ω order horder hvalues).val =
      (P.chevalleyOrigin M ω order horder hvalues).val := by
  let e := P.torusIso
  let f := Iso.refl G_K
  have hsquare : P.pinning.inclusion ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ j_K := by
    rw [show f.hom = 𝟙 G_K from rfl, Category.comp_id, P.inclusion_eq]
  have hnK : normalizerPointsTransportEquiv e f hsquare n = nK := by
    apply Subtype.ext
    change (n : rationalPoints G_K) ≫ f.hom.hom.hom = (nK : rationalPoints G_K)
    rw [show f.hom = 𝟙 G_K from rfl, Grp.id_hom_hom, Category.comp_id]
    exact hn
  let o := P.pinning.chevalleyApartmentOrigin M ω order horder hvalues
  change nK • RootFunctionFamily.transportEquiv e f o.val =
    RootFunctionFamily.transportEquiv e f o.val
  rw [← hnK, ← RootFunctionFamily.transportEquiv_smul e f hsquare n,
    ← KPApartmentData.val_smul, hfix]

end Langlands.GroupScheme.GaloisCompatiblePinningData

namespace Langlands.Geometry.Building.IntegerValuationBuildingData

open Langlands.GroupScheme Langlands.BruhatTits Langlands.FieldTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

local notation "b" => algebraBaseMap k K
local notation "G_K" => baseChanged k K G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion

local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance
private local instance : Mono (j_K : (T_K).toGrp ⟶ G_K).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono

set_option maxHeartbeats 600000 in
/-- A relative normalizer point fixes the descended Chevalley point when its extension
normalizes the upper torus and fixes the split Chevalley valuation. -/
theorem chevalleyPoint_smul_eq_of_splitChevalleyOrigin
    (n : normalizerPoints B.i) (nK : normalizerPoints (T := T_K) j_K)
    (hn : (nK : rationalPoints G_K) = rationalExtend k K G (n : rationalPoints G))
    (hfix : nK • (henselianSplitChevalleyOrigin hv hH P).val =
      (henselianSplitChevalleyOrigin hv hH P).val) :
    n • B.chevalleyPoint hv hH P hj hjc = B.chevalleyPoint hv hH P hj hjc := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let s : B.S ⟶ P.torus := Additive.ofMul (torusCentralizerFactor B.i hj)
  let sK := (CommGroupScheme.baseChange b).map s
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i :=
    torusCentralizerFactor_comp B.i hj
  have hfactor : CommGroupScheme.groupHom sK ≫ j_K = (GroupScheme.baseChange b).map B.i := by
    rw [← hs, Functor.map_comp]
    rfl
  have hfixPoint : nK • henselianSplitChevalleyOrigin hv hH P =
      henselianSplitChevalleyOrigin hv hH P := KPApartmentData.Apartment.ext hfix
  have hPairs : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K := by
    have hrank := rootRankOneFactorization K G_K P.pinning.isConnectedReductive T_K j_K
      (P.isMaximalTorus_baseChange.isMaximalSplitTorus P.isSplitTorus_baseChange)
    exact fun a ha g hg hg1 => (hrank a ha g hg hg1).1.exists
  let restrict (y : (henselianChevalleyApartment hv hH P).Apartment) :
      RootFunctionFamily B.S G :=
    torusFieldRestrictedRootFunctionFamily (T := T_K) (j := j_K)
      B.isMaximalSplitTorus.isSplitSubtorus.1 P.isSplitTorus_baseChange hPairs y.isValuation sK
  let oK := henselianSplitChevalleyOrigin hv hH P
  have hequiv : restrict (nK • oK) = n • restrict oK :=
    torusFieldRestrictedRootFunctionFamily_normalizer_smul s P.inclusion hfactor
      B.isMaximalSplitTorus.isSplitSubtorus.1 P.isSplitTorus_baseChange hPairs oK.isValuation n nK hn
  apply KPApartmentData.Apartment.ext
  change n • restrict oK = restrict oK
  exact hequiv.symm.trans (congrArg restrict hfixPoint)

end Langlands.Geometry.Building.IntegerValuationBuildingData
