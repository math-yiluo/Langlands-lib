import Langlands.Geometry.Building.QuasiSplitChevalleySteinbergValuationStatement
import Langlands.Geometry.Building.IntegerRootReflections
import Langlands.GroupScheme.Rational.CompatiblePinningRestriction
import Langlands.GroupScheme.Rational.RootParametrizationScalars
import Langlands.GroupScheme.Reductive.TorusTransportPinning

/-! # Chevalley–Steinberg coordinates at the quasi-split Chevalley point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory
open Langlands.GroupScheme.SplitExistence Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Split

variable {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom] (p : SplitPinning H)

local instance : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
local instance : p.rootDatum.IsReduced := p.isReduced

variable {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup F)

private local instance : IsAffineHom M.H.X.hom := M.affine
private local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
private local instance : Smooth M.H.X.hom := M.smooth
local instance : IsClosedImmersion M.t.hom.hom.left := M.isMaximalTorus.2.1

variable (ω : AddValuation F (WithTop ℝ)) (order : Fˣ → ℝ)
  (horder : ∀ t : Fˣ, ω (t : F) = ((order t : ℝ) : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard)

local notation "D" => p.chevalleyApartment M ω order horder hvalues
local notation "o" => p.chevalleyApartmentOrigin M ω order horder hvalues

/-- A Chevalley system whose simple unit points have value zero gives the usual
scalar value on every split root group at the pinned origin. -/
private theorem splitChevalleyValue
    (x : ∀ α : p.rootIndex, p.RootParametrization α) (hx : p.IsChevalleySystem x)
    (hsimple : ∀ a : p.base.support, (o).val (p.rootDatum.root a) (x a).unitPoint = 0)
    (α : p.rootIndex) (t : F) : (o).val (p.rootDatum.root α) ((x α).rationalPoint t) = ω t := by
  have hreflect (i j : p.rootIndex)
      (hi : (o).val (p.rootDatum.root i) (x i).unitPoint = 0) :
      (o).val (p.rootDatum.root (p.rootDatum.reflectionPerm i j))
        (x (p.rootDatum.reflectionPerm i j)).unitPoint =
      (o).val (p.rootDatum.root j) (x j).unitPoint := by
    let q := (x i).oppositeFactorPair
    have hq := (x i).oppositeFactorPair_spec
    let n : normalizerPoints p.inclusion := ⟨q.1 * (x i).unitPoint * q.2, hq.2.2⟩
    have hn : (n : rationalPoints H) = (x i).reflectionRepresentative.point := rfl
    have hfix : n • o = o := (D).oppositeFactorPair_smul_eq_self p.isConnectedReductive
      (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) (α := ⟨_, p.root_mem_relativeRoots i⟩)
      (x i).unitPoint_mem (x i).unitPoint_ne_one hq o hi
    have hinv : n⁻¹ • o = o := by rw [inv_smul_eq_iff, hfix]
    have hw : weylAction p.inclusion n = p.rootDatum.reflection i :=
      p.oppositeFactorPair_weylAction i (x i).unitPoint_mem (x i).unitPoint_ne_one hq
    have hv := congrArg (fun y : (D).Apartment => y.val (p.rootDatum.root j) (x j).unitPoint) hinv
    rw [KPApartmentData.val_smul, RootFunctionFamily.smul_apply, inv_inv, hw,
      ← RootPairing.root_reflectionPerm, Subgroup.coe_inv, inv_inv, hn] at hv
    rcases hx.2 i j (p.rootDatum.reflectionPerm i j) (RootPairing.root_reflectionPerm ..) with h | h
    · rwa [h] at hv
    · rwa [h, (o).isValuation.apply_inv] at hv
  have hzero : (o).val (p.rootDatum.root α) (x α).unitPoint = 0 := by
    refine p.base.induction_reflect α
      (p := fun j => (o).val (p.rootDatum.root j) (x j).unitPoint = 0) ?_ ?_ ?_
    · intro i hi
      exact (hreflect i i hi).trans hi
    · intro i hi
      exact hsimple ⟨i, hi⟩
    · intro i j hi hj
      exact (hreflect j i (hsimple ⟨j, hj⟩)).trans hi
  let y := p.chevalleyRootParametrization M α
  have hy (c : F) : (o).val (p.rootDatum.root α) (y.rationalPoint c) = ω c := by
    rw [p.chevalleyRootParametrization_rationalPoint]
    exact p.chevalleyApartmentOrigin_value M ω order horder hvalues α c
  have hscale : ω ((x α).comparisonScalar y) = 0 := by
    rw [← hy, ← one_mul ((x α).comparisonScalar y), ← (x α).rationalPoint_eq_comparisonScalar y]
    exact hzero
  rw [(x α).rationalPoint_eq_comparisonScalar y, hy, AddValuation.map_mul, hscale, add_zero]

end Split

/-- Express the restricted value theorem using a list of representatives and its mapped
product. Each position carries a root and a point of the corresponding root group. -/
private theorem torusRestrictedValue_eq_of_list
    {F : Type u} [Field F] {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [Smooth H.X.hom]
    {j : T.toGrp ⟶ H} [Mono j.hom.hom.left] {φ : RootFunctionFamily T H}
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs j) (hφ : IsRootDatumValuation j φ)
    (f : S ⟶ T) {a : characterLattice S}
    (ha : a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j))
    (hhigh : ∀ χ ∈ relativeRoots j, ∀ n : ℕ, 2 ≤ n → f ≫ χ ≠ n • a)
    {J : Type*} (l : List J) (hlen : 0 < l.length)
    (A : Fin l.length → characterLattice T) (hinj : Function.Injective A)
    (hrange : Set.range A = {χ | χ ∈ relativeRoots j ∧ f ≫ χ = a})
    (X : J → rationalPoints H)
    (hX : ∀ i : Fin l.length, X (l.get i) ∈ rootGroupPoints j (A i))
    (c : ℝ) (hval : ∀ i : Fin l.length, φ (A i) (X (l.get i)) = c) :
    torusRestrictedRootFunctionFamily hS hT hE hφ f a (l.map X).prod = c := by
  let Z (i : Fin l.length) : (RelativeRoot.subgroup j (A i)).carrier (Over.mk (𝟙 _)) :=
    ⟨X (l.get i), hX i⟩
  have hprod : RelativeRoot.rootPointsProduct j A (Over.mk (𝟙 _)) Z = (l.map X).prod := by
    change (List.ofFn fun i : Fin l.length => X (l.get i)).prod = (l.map X).prod
    exact congrArg List.prod (List.ofFn_getElem_eq_map l X)
  rw [← hprod]
  exact torusRestrictedRootFunctionFamily_eq_of_coordinates hS hT hE hφ f ha
    hhigh hlen A hinj hrange Z c hval

section Galois

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

local notation "b" => algebraBaseMap k K
local notation "G_K" => baseChanged k K G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) P.torus
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) P.inclusion
local notation "R" => P.transportedRootDatum

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance
local instance : IsClosedImmersion (j_K).hom.hom.left := P.isMaximalTorus_baseChange.2.1
local instance : IsClosedImmersion P.pinning.inclusion.hom.hom.left :=
  P.pinning.isMaximalTorus.2.1

local notation "ρ" => IsRootDatumOf.galoisRootIndexEquiv k K P.inclusion P.transportedRootDatum_isRootDatum

private theorem isGaloisImage_iff_index (σ : K ≃ₐ[k] K) (α β : P.pinning.rootIndex) :
    P.IsGaloisImage σ α β ↔ ρ σ α = β := by
  change (R).root β = characterLattice.galoisRepresentation k K P.torus σ ((R).root α) ↔ _
  rw [← IsRootDatumOf.galoisRootIndexEquiv_root k K P.inclusion P.transportedRootDatum_isRootDatum]
  exact ⟨fun h => ((R).root.injective h).symm, fun h => by rw [h]⟩

private abbrev IsRootConjugateList (l : List (K ≃ₐ[k] K)) (α : P.pinning.rootIndex) : Prop :=
  (∀ σ : K ≃ₐ[k] K, ∃ τ ∈ l, ∀ β, P.IsGaloisImage σ α β ↔ P.IsGaloisImage τ α β) ∧
  l.Pairwise (fun σ τ => ∀ β, P.IsGaloisImage σ α β → ¬ P.IsGaloisImage τ α β)

/-- The order on the representative list gives an injective enumeration of the orbit. -/
private theorem conjugateList_indices {l : List (K ≃ₐ[k] K)} {α : P.pinning.rootIndex}
    (hl : IsRootConjugateList P l α) :
    0 < l.length ∧ Function.Injective (fun i : Fin l.length => ρ (l.get i) α) ∧
      ∀ σ : K ≃ₐ[k] K, ∃ i : Fin l.length, ρ (l.get i) α = ρ σ α := by
  have hcover (σ : K ≃ₐ[k] K) : ∃ i : Fin l.length, ρ (l.get i) α = ρ σ α := by
    obtain ⟨τ, hτ, he⟩ := hl.1 σ
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hτ
    refine ⟨i, (isGaloisImage_iff_index P _ _ _).mp ?_⟩
    rw [hi]
    exact (he _).mp ((isGaloisImage_iff_index P _ _ _).mpr rfl)
  have hne (i j : Fin l.length) (hij : i < j) : ρ (l.get i) α ≠ ρ (l.get j) α := by
    intro h
    exact (List.pairwise_iff_get.mp hl.2 i j hij) (ρ (l.get i) α)
      ((isGaloisImage_iff_index P _ _ _).mpr rfl) ((isGaloisImage_iff_index P _ _ _).mpr h.symm)
  refine ⟨Nat.zero_lt_of_lt (hcover 1).choose.isLt, ?_, hcover⟩
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hne i j hij h).elim
  · exact hij
  · exact (hne j i hij h.symm).elim

private theorem conjugateCoordinate_mem
    (α : P.pinning.rootIndex) (x : P.pinning.RootParametrization α)
    (t : K) (σ : K ≃ₐ[k] K) :
    rationalConjugate k K G σ (x.rationalPoint t) ∈ rootGroupPoints j_K ((R).root (ρ σ α)) := by
  have hs : P.pinning.inclusion ≫ (Iso.refl (G_K)).hom =
      CommGroupScheme.groupHom P.torusIso.hom ≫ j_K := by
    simpa only [Iso.refl_hom, Category.comp_id] using P.inclusion_eq
  have hm := (rootGroupPoints_transport_iff P.torusIso (Iso.refl (G_K)) hs
    (P.pinning.rootDatum.root α) (x.rationalPoint t)).mpr (x.rationalPoint_mem t)
  have hid : rationalPoints.map (Iso.refl (G_K)).hom (x.rationalPoint t) = x.rationalPoint t := by
    rw [rationalPoints.map_apply, Iso.refl_hom]
    exact Category.comp_id _
  rw [hid, ← P.transportedRootDatum_root] at hm
  rw [IsRootDatumOf.galoisRootIndexEquiv_root]
  exact (RelativeRoot.rationalConjugate_mem_subgroup_iff k K P.inclusion σ _ _).mpr hm

section Valuation

variable [IsGalois k K] {v : Valuation k (WithZero (Multiplicative ℤ))}
  (hv : Function.Surjective v) (hH : HenselianLocalRing v.valuationSubring)

local notation "ω" => henselianSeparableAddValuation v hH K
local notation "o_K" => henselianSplitChevalleyOrigin hv hH P

private theorem conjugateValue (σ : K ≃ₐ[k] K) (α : P.pinning.rootIndex)
    (g : rationalPoints (G_K)) :
    (o_K).val ((R).root (ρ σ α)) (rationalConjugate k K G σ g) = (o_K).val ((R).root α) g := by
  rw [IsRootDatumOf.galoisRootIndexEquiv_root]
  have h := RootFunctionFamily.galoisAction_apply_conjugate k K P.torus G σ
    (o_K).val ((R).root α) g
  rwa [galoisAction_henselianSplitChevalleyOrigin hv hH P σ] at h

private theorem splitCoordinateValue
    (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α)
    (hx : P.IsChevalleySteinbergSystem x) (hRef : P.RefinesPinning x)
    (α : P.pinning.rootIndex) (t : K) :
    (o_K).val ((R).root α) ((x α).rationalPoint t) = ω t := by
  let order : Kˣ → ℝ := fun z => Multiplicative.toAdd (henselianUnitsOrder v hH K z)
  let horder := henselianUnitsOrder_coe v hH K
  let hvalues := three_le_encard_range_henselianSeparableAddValuation v hH K hv
  let M := P.pinning.chevalleyGroup
  let y := P.pinning.chevalleyApartmentOrigin M ω order horder hvalues
  have hsimple (i : P.pinning.base.support) :
      y.val (P.pinning.rootDatum.root i) (x i).unitPoint = 0 := by
    have h := P.pinning.chevalleyApartmentOrigin_normalizedRootValue
      M ω order horder hvalues i (P.rootMaps i) 1
    rw [AddValuation.map_one] at h
    change y.val (P.pinning.rootDatum.root i) (P.rootMaps i).unitPoint = 0 at h
    rcases hRef i with hi | hi
    · rwa [hi]
    · rwa [hi, y.isValuation.apply_inv]
  rw [P.transportedRootDatum_root]
  change (P.chevalleyOrigin M ω order horder hvalues).val
    (characterLattice.congr P.torusIso (P.pinning.rootDatum.root α)) _ = _
  rw [P.chevalleyOrigin_value]
  exact splitChevalleyValue P.pinning M ω order horder hvalues x hx.1 hsimple α t

variable [FiniteDimensional k K] (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)

local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "S_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) B.i
local notation "s_K" => CategoryTheory.Functor.map (CommGroupScheme.baseChange b) s
local notation "a_K" a => characterLattice.baseChange b B.S a
set_option quotPrecheck false in
local notation "hS" => (B.isMaximalSplitTorus.isSplitSubtorus.1 : IsSplitTorus B.S.toGrp)
local notation "hT" => P.isSplitTorus_baseChange

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem factor_comp : CommGroupScheme.groupHom s ≫ P.inclusion = B.i :=
  torusCentralizerFactor_comp B.i hj

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem factor_baseChange_comp : CommGroupScheme.groupHom s_K ≫ j_K = i_K := by
  calc
    _ = (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s ≫ P.inclusion) := by
      rw [Functor.map_comp]
      rfl
    _ = _ := congrArg (GroupScheme.baseChange b).map (factor_comp P B hj)

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem splitHasOppositeFactorPairs : RelativeRoot.HasOppositeFactorPairs (T := T_K) j_K :=
  fun a ha g hg hg1 => ((rootRankOneFactorization K (G_K) P.pinning.isConnectedReductive T_K j_K
    (P.isMaximalTorus_baseChange.isMaximalSplitTorus hT)) a ha g hg hg1).1.exists

private abbrev IsChevalleyLift (α : P.pinning.rootIndex) (a : characterLattice B.S) : Prop :=
  s_K ≫ (R).root α = a_K a

include hjc in
omit [IsGalois k K] [FiniteDimensional k K] in
private theorem relativeRoot_of_lift {α : P.pinning.rootIndex} {a : characterLattice B.S}
    (ha : IsChevalleyLift P B hj α a) : a ∈ relativeRoots B.i := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by simpa only [factor_comp P B hj] using hj
  obtain ⟨c, hc, heq⟩ := P.exists_relativeRoot_restrict s hS hT hcent α
  rw [P.restrictMap_comp_root] at heq
  have hac := ((hS).characterLattice_baseChange_bijective b B.S).1 (ha.symm.trans heq)
  subst c
  simpa only [factor_comp P B hj] using hc

include hjc in
omit [IsGalois k K] [FiniteDimensional k K] in
private theorem baseChangedRelativeRoot_of_lift {α : P.pinning.rootIndex}
    {a : characterLattice B.S} (ha : IsChevalleyLift P B hj α a) :
    (a_K a) ∈ relativeRoots (T := S_K) (CommGroupScheme.groupHom s_K ≫ j_K) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  rw [factor_baseChange_comp P B hj]
  exact (mem_roots_baseChange_iff (K := K) G B.S hS B.i a).mpr
    (relativeRoot_of_lift P B hj hjc ha)

include hjc in
private theorem galoisIndex_of_lifts {α β : P.pinning.rootIndex} {a : characterLattice B.S}
    (ha : IsChevalleyLift P B hj α a) (hb : IsChevalleyLift P B hj β a) :
    ∃ σ : K ≃ₐ[k] K, ρ σ α = β := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by simpa only [factor_comp P B hj] using hj
  have hmax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    simpa only [factor_comp P B hj] using B.isMaximalSplitTorus
  obtain ⟨σ, hσ⟩ := P.exists_galois_of_restrict_eq s hS hT hmax hjc hcent (r := β) (r₀ := α)
    (by simpa only [P.restrictMap_comp_root] using hb.trans ha.symm)
  exact ⟨σ, (isGaloisImage_iff_index P σ α β).mp hσ⟩

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem lift_galoisIndex {α : P.pinning.rootIndex} {a : characterLattice B.S}
    (ha : IsChevalleyLift P B hj α a) (σ : K ≃ₐ[k] K) :
    IsChevalleyLift P B hj (ρ σ α) a := by
  change s_K ≫ (R).root (ρ σ α) = a_K a
  rw [IsRootDatumOf.galoisRootIndexEquiv_root, ← characterLattice.galoisRepresentation_precompose,
    ha, characterLattice.galoisRepresentation_baseChange]

private theorem chevalleyPoint_val_restrict (a : characterLattice B.S) (g : rationalPoints G) :
    letI : Smooth (G_K).X.hom := P.pinning.isConnectedReductive.smooth
    (B.chevalleyPoint hv hH P hj hjc).val a g =
      torusRestrictedRootFunctionFamily ((hS).baseChange b) hT (splitHasOppositeFactorPairs P)
        (o_K).isValuation s_K (a_K a) (rationalExtend k K G g) := rfl

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem mem_transportedRootRange {χ : characterLattice (T_K)}
    (hχ : χ ∈ relativeRoots (T := T_K) j_K) : χ ∈ Set.range (R).root := by
  rw [P.transportedRootDatum_isRootDatum.2.1]
  exact hχ

include hjc in
omit [IsGalois k K] [FiniteDimensional k K] in
private theorem noHigherRoot_of_noDouble
    {a : characterLattice B.S} (hdouble : 2 • a ∉ relativeRoots B.i) :
    ∀ χ ∈ relativeRoots (T := T_K) j_K, ∀ n : ℕ, 2 ≤ n → s_K ≫ χ ≠ n • (a_K a) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  intro χ hχ n hn heq
  obtain ⟨β, hβχ⟩ := mem_transportedRootRange P hχ
  have hβ : IsChevalleyLift P B hj β (n • a) := by
    change s_K ≫ (R).root β = a_K (n • a)
    rwa [hβχ, map_nsmul]
  have hroot := relativeRoot_of_lift P B hj hjc hβ
  have hn' := B.hasOppositeFactorPairs.eq_one_or_two_of_nsmul_mem B.i hS hroot
  have : n = 2 := by omega
  subst n
  exact hdouble hroot

include hjc in
private theorem range_conjugateList_roots
    {a : characterLattice B.S} {α : P.pinning.rootIndex} {l : List (K ≃ₐ[k] K)}
    (ha : IsChevalleyLift P B hj α a) (hl : IsRootConjugateList P l α) :
    Set.range (fun j : Fin l.length => (R).root (ρ (l.get j) α)) =
      {χ | χ ∈ relativeRoots (T := T_K) j_K ∧ s_K ≫ χ = a_K a} := by
  obtain ⟨-, -, hcover⟩ := conjugateList_indices P hl
  ext χ
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨P.transportedRoot_mem_roots _, lift_galoisIndex P B hj ha _⟩
  · rintro ⟨hχ, heq⟩
    obtain ⟨β, hβχ⟩ := mem_transportedRootRange P hχ
    have hβ : IsChevalleyLift P B hj β a := by
      change s_K ≫ (R).root β = a_K a
      rwa [hβχ]
    obtain ⟨σ, hσ⟩ := galoisIndex_of_lifts P B hj hjc ha hβ
    obtain ⟨j, hj⟩ := hcover σ
    exact ⟨j, (congrArg (R).root (hj.trans hσ)).trans hβχ⟩

set_option maxHeartbeats 1600000 in
/-- For a root with no double, the ordered product contains exactly its lift coordinates. -/
private theorem singleCoordinateValue
    (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α)
    (hx : P.IsChevalleySteinbergSystem x) (hRef : P.RefinesPinning x)
    {a : characterLattice B.S} {α : P.pinning.rootIndex}
    (ha : IsChevalleyLift P B hj α a) (hdouble : 2 • a ∉ relativeRoots B.i)
    {t : K} (ht : t ≠ 0) {l : List (K ≃ₐ[k] K)} (hl : IsRootConjugateList P l α)
    (g : rationalPoints G)
    (hg : rationalExtend k K G g =
      (l.map fun σ => rationalConjugate k K G σ ((x α).rationalPoint t)).prod) :
    (B.chevalleyPoint hv hH P hj hjc).val a g = ω t := by
  let : Smooth (G_K).X.hom := P.pinning.isConnectedReductive.smooth
  have haK := baseChangedRelativeRoot_of_lift P B hj hjc ha
  obtain ⟨hlen, hinj, -⟩ := conjugateList_indices P hl
  let A (j : Fin l.length) := (R).root (ρ (l.get j) α)
  have hrange : Set.range A = {χ | χ ∈ relativeRoots (T := T_K) j_K ∧ s_K ≫ χ = a_K a} := by
    exact range_conjugateList_roots P B hj hjc ha hl
  let X (σ : K ≃ₐ[k] K) : rationalPoints G_K :=
    rationalConjugate k K G σ ((x α).rationalPoint t)
  have hX (j : Fin l.length) : X (l.get j) ∈ rootGroupPoints j_K (A j) :=
    conjugateCoordinate_mem P α (x α) t (l.get j)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp ((ω).ne_top_iff.mpr ht)
  have hval (j : Fin l.length) : (o_K).val (A j) (X (l.get j)) = (c : WithTop ℝ) :=
    (conjugateValue P hv hH (l.get j) α ((x α).rationalPoint t)).trans
      ((splitCoordinateValue P hv hH x hx hRef α t).trans hc.symm)
  rw [chevalleyPoint_val_restrict P hv hH B hj hjc a g, hg, ← hc]
  exact torusRestrictedValue_eq_of_list
    (S := S_K) (T := T_K) (H := G_K) (j := j_K) (φ := (o_K).val)
    ((hS).baseChange b) hT (splitHasOppositeFactorPairs P) (o_K).isValuation s_K
    (a := a_K a) haK (noHigherRoot_of_noDouble P B hj hjc hdouble) l hlen A
    ((R).root.injective.comp hinj) hrange X hX c hval

include hjc in
omit [IsGalois k K] [FiniteDimensional k K] in
private theorem restrictsToLine (a : characterLattice B.S) :
    RestrictsToMultipliableLine s_K (R) (a_K a) := by
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  let : IsAffineHom P.torus.toGrp.X.hom := hjc.isAffineHom
  let : LocallyOfFiniteType P.torus.toGrp.X.hom := hjc.locallyOfFiniteType
  have : Mono (CommGroupScheme.groupHom s ≫ P.inclusion).hom.hom.left := by
    rw [factor_comp P B hj]
    infer_instance
  have hcent : (torusCentralizer (CommGroupScheme.groupHom s ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by simpa only [factor_comp P B hj] using hj
  have hE : RelativeRoot.HasOppositeFactorPairs (CommGroupScheme.groupHom s ≫ P.inclusion) := by
    simpa only [factor_comp P B hj] using B.hasOppositeFactorPairs
  intro i n hi
  apply P.restrictsToMultipliableLine s hS hT hcent hE a i n
  rwa [P.restrictMap_comp_root]

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem doubleLift_of_piece {a : characterLattice B.S} {α α' δ : P.pinning.rootIndex}
    (h : IsMultipliablePiece s_K (R) (a_K a) α α' δ) :
    IsChevalleyLift P B hj δ (2 • a) := by
  change s_K ≫ (R).root δ = a_K (2 • a)
  rw [h.2.2.2, Preadditive.comp_add, h.1, h.2.1, map_nsmul, two_nsmul]

set_option maxHeartbeats 800000 in
/-- The representatives of the sum root enumerate the pieces, with the two roots
over the short root ordered by their images under the same representatives. -/
private def pieceFamilyOfList {a : characterLattice B.S} {α α' δ : P.pinning.rootIndex}
    (hline : RestrictsToMultipliableLine s_K (R) (a_K a))
    (hpc : IsMultipliablePiece s_K (R) (a_K a) α α' δ)
    {l : List (K ≃ₐ[k] K)} (hl : IsRootConjugateList P l δ) :
    PieceFamily s_K (R) (a_K a) := by
  have hδ := doubleLift_of_piece P B hj hpc
  obtain ⟨-, hinj, hcover⟩ := conjugateList_indices P hl
  let lp (j : Fin l.length) := ρ (l.get j) α
  let lq (j : Fin l.length) := ρ (l.get j) α'
  let lm (j : Fin l.length) := ρ (l.get j) δ
  have hp (σ : K ≃ₐ[k] K) : IsMultipliablePiece s_K (R) (a_K a) (ρ σ α) (ρ σ α') (ρ σ δ) := by
    have hsym := isPieceSymmetry_galois s P.inclusion P.transportedRootDatum_isRootDatum a σ
    exact ⟨lift_galoisIndex P B hj hpc.1 σ, lift_galoisIndex P B hj hpc.2.1 σ,
      fun h => hpc.2.2.1 (hsym.index_injective h), hsym.root_add δ α α' hpc.2.2.2⟩
  have hsame {p q m p' q' m' : P.pinning.rootIndex}
      (h : IsMultipliablePiece s_K (R) (a_K a) p q m)
      (h' : IsMultipliablePiece s_K (R) (a_K a) p' q' m') (heq : p = p') : m = m' := by
    subst p'
    have hq := partner_unique hline h.1 h.2.1 h'.2.1 h.2.2.1
      (piece_pairing_pq hline h.1 h.2.1 h.2.2.1 h.2.2.2)
      (piece_pairing_pq hline h'.1 h'.2.1 h'.2.2.1 h'.2.2.2)
    apply (R).root.injective
    rw [h.2.2.2, h'.2.2.2, hq]
  have htwo (i : P.pinning.rootIndex) (hi : s_K ≫ (R).root i = (2 : ℤ) • (a_K a)) :
      ∃ j, i = lm j := by
    have hi' : IsChevalleyLift P B hj i (2 • a) := by
      change s_K ≫ (R).root i = a_K (2 • a)
      rw [map_nsmul, two_nsmul]
      simpa only [two_zsmul] using hi
    obtain ⟨σ, hσ⟩ := galoisIndex_of_lifts P B hj hjc hδ hi'
    obtain ⟨j, hj⟩ := hcover σ
    exact ⟨j, hσ.symm.trans hj.symm⟩
  refine ⟨l.length, lp, lq, lm, fun j => hp (l.get j), ?_, hinj, ?_, htwo⟩
  · intro j j' hne
    let h := hp (l.get j)
    let h' := hp (l.get j')
    exact ⟨fun e => hne (hinj (hsame h h' e.symm)),
      fun e => hne (hinj (hsame h.swap h' e.symm)),
      fun e => hne (hinj (hsame h h'.swap e.symm)),
      fun e => hne (hinj (hsame h.swap h'.swap e.symm))⟩
  · intro i hi
    obtain ⟨σ, hσ⟩ := galoisIndex_of_lifts P B hj hjc hpc.1 hi
    have h := hp σ
    have hsum : s_K ≫ (R).root (ρ σ δ) = (2 : ℤ) • (a_K a) := by
      rw [h.2.2.2, Preadditive.comp_add, h.1, h.2.1, two_zsmul]
    obtain ⟨j, hj⟩ := htwo _ hsum
    have hsum' : (R).root i + (R).root (ρ σ α') = (R).root (lm j) := by
      rw [← hσ, ← h.2.2.2, hj]
    rcases piece_decomposition_unique hline (hp (l.get j)) hi h.2.1 hsum' with h' | h'
    · exact ⟨j, Or.inl h'.1⟩
    · exact ⟨j, Or.inr h'.1⟩

set_option maxHeartbeats 2600000 in
/-- Rationality exchanges the two coordinates over the short root in each piece.
Their half-depth bounds determine the restricted value from the sum coordinate. -/
private theorem multipliableCoordinateBound
    (x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α)
    (hx : P.IsChevalleySteinbergSystem x) (hRef : P.RefinesPinning x)
    {a : characterLattice B.S} {α α' δ : P.pinning.rootIndex}
    (hpc : IsMultipliablePiece s_K (R) (a_K a) α α' δ)
    {l : List (K ≃ₐ[k] K)} (hl : IsRootConjugateList P l δ)
    (u w t : K) (g : rationalPoints G)
    (hg : rationalExtend k K G g = (l.map fun σ => rationalConjugate k K G σ
      ((x α').rationalPoint w * (x α).rationalPoint u * (x δ).rationalPoint t)).prod)
    (r : ℝ) :
    ((r : WithTop ℝ) ≤ (B.chevalleyPoint hv hH P hj hjc).val a g ↔
      ((2 * r : ℝ) : WithTop ℝ) ≤ ω t) := by
  let : Smooth (G_K).X.hom := P.pinning.isConnectedReductive.smooth
  let : (P.pinning.rootDatum).IsReduced := P.pinning.isReduced
  let : (R).IsReduced := torusTransportRootDatum_isReduced P.torusIso P.pinning.rootDatum
  let : HasUniqueDiv (TensorProduct ℤ ℚ (characterLattice (T_K))) := HasUniqueDiv.of_module_rat _
  let : IsAddTorsionFree (characterLattice (T_K)) :=
    (hT).character_toRat_injective.isAddTorsionFree Langlands.LinearAlgebra.RationalSpan.toRat
  have hSK := (hS).baseChange b
  have hE := splitHasOppositeFactorPairs P
  have hPK := P.transportedRootDatum_isRootDatum
  have hG := P.pinning.isConnectedReductive
  have hi := P.isMaximalTorus_baseChange.isMaximalSplitTorus hT
  have hjK : IsClosedSubgroup j_K := P.isMaximalTorus_baseChange.2.1
  let D := henselianChevalleyApartment hv hH P
  have haK := baseChangedRelativeRoot_of_lift P B hj hjc hpc.1
  have hline := restrictsToLine P B hj hjc a
  let F := pieceFamilyOfList P B hj hjc hline hpc hl
  have hlen : 0 < F.r := (conjugateList_indices P hl).1
  have hn := hSK.nsmul_character_injective haK.1
  have hinj := F.enum_injective hn
  have hrange := F.range_enum j_K hPK hline hn
  let X (j : Fin F.r) := rationalConjugate k K G (l.get j) ((x α').rationalPoint w)
  let Z (j : Fin F.r) := rationalConjugate k K G (l.get j) ((x δ).rationalPoint t)
  let Y (j : Fin F.r) := rationalConjugate k K G (l.get j) ((x α).rationalPoint u)
  have hX (j : Fin F.r) : X j ∈ rootGroupPoints j_K ((R).root (F.lq j)) :=
    conjugateCoordinate_mem P α' (x α') w (l.get j)
  have hZ (j : Fin F.r) : Z j ∈ rootGroupPoints j_K ((R).root (F.lm j)) :=
    conjugateCoordinate_mem P δ (x δ) t (l.get j)
  have hY (j : Fin F.r) : Y j ∈ rootGroupPoints j_K ((R).root (F.lp j)) :=
    conjugateCoordinate_mem P α (x α) u (l.get j)
  have hprod : rationalExtend k K G g = F.tripleProd X Z Y := by
    rw [hg, ← List.ofFn_getElem_eq_map]
    unfold PieceFamily.tripleProd
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    funext j
    simp only [map_mul]
    change X j * Y j * Z j = X j * Z j * Y j
    have hs := (F.piece j).swap
    have hc : Commute (Z j) (Y j) :=
      piece_commute_m_q (S := S_K) (T := T_K) (P := (R)) (a := a_K a) (f := s_K)
        (lp := F.lq j) (lq := F.lp j) (lm := F.lm j)
        j_K hT hPK hline hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 (hZ j) (hY j)
    rw [mul_assoc, mul_assoc, hc.eq]
  have hsub : F.tripleProd X Z Y ∈ rootGroupPoints (CommGroupScheme.groupHom s_K ≫ j_K) (a_K a) := by
    unfold PieceFamily.tripleProd
    apply Subgroup.list_prod_mem
    intro p hp
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
    have h := F.piece j
    have hle (i : P.pinning.rootIndex) {n : ℕ} (hn : 0 < n)
        (heq : s_K ≫ (R).root i = n • (a_K a)) :
        rootGroupPoints j_K ((R).root i) ≤
          rootGroupPoints (CommGroupScheme.groupHom s_K ≫ j_K) (a_K a) :=
      rootGroupPoints_le_comp (S := S_K) (T := T_K) (f := s_K) (c := a_K a)
        (χ := (R).root i) j_K hT hE hSK haK.1 (P.transportedRoot_mem_roots i) hn heq
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact hle (F.lq j) one_pos (by rw [h.2.1, one_smul]) (hX j)
    · exact hle (F.lm j) two_pos
        (by rw [h.2.2.2, Preadditive.comp_add, h.1, h.2.1, two_nsmul]) (hZ j)
    · exact hle (F.lp j) one_pos (by rw [h.1, one_smul]) (hY j)
  have hsym (σ : K ≃ₐ[k] K) : IsPieceSymmetry j_K (R) s_K (a_K a)
      (rationalConjugate k K G σ) (ρ σ) :=
    isPieceSymmetry_galois s P.inclusion hPK a σ
  have hswap (j : Fin F.r) : ∃ σ : K ≃ₐ[k] K, ρ σ (F.lp j) = F.lq j ∧
      ρ σ (F.lm j) = F.lm j ∧ rationalConjugate k K G σ (Y j) = X j ∧
      rationalConjugate k K G σ (Z j * (X j * Y j * (X j)⁻¹ * (Y j)⁻¹)) = Z j := by
    obtain ⟨σ, hσ⟩ := galoisIndex_of_lifts P B hj hjc (F.piece j).1 (F.piece j).2.1
    have hfix : rationalConjugate k K G σ (F.tripleProd X Z Y) = F.tripleProd X Z Y := by
      rw [← hprod, rationalConjugate_rationalExtend]
    obtain ⟨hm, hY', -, hZ'⟩ :=
      PieceFamily.swap_of_symmetry (S := S_K) (T := T_K) (G := G_K)
        (P := (R)) (f := s_K) (a := a_K a) j_K hT hPK hE hline F hSK haK.1 hinj hrange
        («s» := rationalConjugate k K G σ) (σi := ρ σ) (hsym σ)
        (x := X) (z := Z) (y := Y) hX hZ hY hsub hfix (l := j) hσ
    exact ⟨σ, hσ, hm, hY', hZ'⟩
  rw [chevalleyPoint_val_restrict P hv hH B hj hjc a g, hprod]
  by_cases ht : t = 0
  · have hzero : (x δ).rationalPoint t = 1 := by
      rw [ht]
      simp [SplitPinning.RootParametrization.rationalPoint]
    have hZ1 (j : Fin F.r) : Z j = 1 := by
      change rationalConjugate k K G (l.get j) ((x δ).rationalPoint t) = 1
      rw [hzero, map_one]
    have htrivial : F.tripleProd X Z Y = 1 := by
      unfold PieceFamily.tripleProd
      apply List.prod_eq_one
      intro p hp
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hp
      obtain ⟨σ, -, -, hY', hZ'⟩ := hswap j
      obtain ⟨hx1, hy1⟩ :=
        PieceFamily.eq_one_of_swap (S := S_K) (T := T_K) (G := G_K)
          (P := (R)) (f := s_K) (a := a_K a) j_K hT hjK hPK hE hline D hG hi o_K F
          («s» := rationalConjugate k K G σ) (σi := ρ σ) (hsym σ)
          (x := X) (z := Z) (y := Y) hX hY (l := j) hY' hZ' (hZ1 j)
      simp only [hx1, hy1, hZ1 j, mul_one]
    rw [htrivial, torusRestrictedRootFunctionFamily_one, ht, AddValuation.map_zero]
    simp
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp ((ω).ne_top_iff.mpr ht)
    have hzc (j : Fin F.r) : (o_K).val ((R).root (F.lm j)) (Z j) = (c : WithTop ℝ) :=
      (conjugateValue P hv hH (l.get j) δ _).trans
        ((splitCoordinateValue P hv hH x hx hRef δ t).trans hc.symm)
    have hbounds (j : Fin F.r) :
        ((c / 2 : ℝ) : WithTop ℝ) ≤ (o_K).val ((R).root (F.lq j)) (X j) ∧
        ((c / 2 : ℝ) : WithTop ℝ) ≤ (o_K).val ((R).root (F.lp j)) (Y j) := by
      obtain ⟨σ, hσ, hm, hY', hZ'⟩ := hswap j
      have hxy := conjugateValue P hv hH σ (F.lp j) (Y j)
      rw [hσ, hY'] at hxy
      have hcomm := conjugateValue P hv hH σ (F.lm j)
        (Z j * (X j * Y j * (X j)⁻¹ * (Y j)⁻¹))
      rw [hm, hZ'] at hcomm
      have h := PieceFamily.half_le (S := S_K) (T := T_K) (G := G_K)
        (P := (R)) (f := s_K) (a := a_K a) j_K hT hjK hPK hE hline D hG hi o_K F
        (x := X) (z := Z) (y := Y) hX hZ hY (l := j) (κ := c) (hzc j) hxy hcomm.symm
      exact ⟨h, h.trans_eq hxy⟩
    have hvalue := PieceFamily.tripleProd_value (S := S_K) (T := T_K) (G := G_K)
      (P := (R)) (f := s_K) (a := a_K a) j_K F hSK hT hE (φ := (o_K).val)
      (o_K).isValuation haK hinj hrange hlen (x := X) (z := Z) (y := Y) hX hZ hY
      (c / 2) (fun j => by rw [show 2 * (c / 2) = c by ring]; exact hzc j) (fun j => (hbounds j).1)
      (fun j => (hbounds j).2)
    rw [hvalue, ← hc, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

end Valuation

end Galois

set_option maxHeartbeats 800000 in
/-- The relative Chevalley root functions take their coordinate values on the
rational products of the Chevalley–Steinberg system. -/
theorem quasiSplitChevalleySteinbergValuation : QuasiSplitChevalleySteinbergValuationStatement.{u} := by
  intro k K _ _ _ _ _ G _ v hv hH B P hj hjc
  dsimp only
  intro x hx hRef
  refine ⟨?_, ?_⟩
  · intro a α ha hdouble _ t ht _ l hl g hg
    exact singleCoordinateValue P hv hH B hj hjc x hx hRef ha hdouble ht hl g hg
  · intro a α α' δ ha ha' hne hsum l hl
    have hsum' : P.transportedRootDatum.root δ =
        P.transportedRootDatum.root α + P.transportedRootDatum.root α' := by
      rw [P.transportedRootDatum_root δ, P.transportedRootDatum_root α,
        P.transportedRootDatum_root α', hsum, map_add]
    have hpc := (show IsMultipliablePiece _
      P.transportedRootDatum (characterLattice.baseChange (algebraBaseMap k K) B.S a) α α' δ
      from ⟨ha, ha', hne, hsum'⟩)
    refine ⟨?_, ?_⟩
    · intro u w t g hg r
      exact multipliableCoordinateBound P hv hH B hj hjc x hx hRef hpc hl u w t g hg r
    · intro t ht g hg
      let : Smooth G.X.hom := B.isConnectedReductive.smooth
      have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
      have hdouble : 2 • (2 • a) ∉ relativeRoots B.i := by
        intro h
        have hfour : (4 : ℕ) • a ∈ relativeRoots B.i := by
          rw [show (4 : ℕ) = 2 * 2 by decide, mul_smul]
          exact h
        have := B.hasOppositeFactorPairs.eq_one_or_two_of_nsmul_mem B.i hS hfour
        omega
      exact singleCoordinateValue P hv hH B hj hjc x hx hRef
        (doubleLift_of_piece P B hj hpc) hdouble ht hl g hg

end Langlands.Geometry.Building
