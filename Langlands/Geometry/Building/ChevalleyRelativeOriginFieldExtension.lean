import Langlands.Geometry.Building.ChevalleyOriginFieldExtension
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.Geometry.Building.ChamberRankOne

/-! # Relative Chevalley origins in a tower of splitting fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory
open Langlands.GroupScheme.StarActionFiniteStage

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {order : kˣ → ℝ}

/-- When roots occur in opposite pairs, inclusion of every finite root level
between two points in one apartment implies equality of the points. -/
theorem eq_of_filtration_le {D : KPApartmentData i order} {x y : D.Apartment}
    (hneg : ∀ a ∈ relativeRoots i, -a ∈ relativeRoots i)
    (hle : ∀ a ∈ relativeRoots i, ∀ r : ℝ, D.filtration x a r ≤ D.filtration y a r) :
    x = y := by
  obtain ⟨w, rfl⟩ := exists_mk_vadd_eq x y
  have hnonneg : ∀ a ∈ relativeRoots i, 0 ≤ eval S a w := by
    intro a ha
    obtain ⟨g, hg, hfinite⟩ := x.isValuation.exists_ne_top ha
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfinite
    have hx : g ∈ D.filtration x a r := mem_filtration.2 ⟨hg, hr.le⟩
    have hy := (mem_filtration.1 (hle a ha r hx)).2
    rw [val_mk_vadd_apply, ← hr, ← WithTop.coe_add, WithTop.coe_le_coe] at hy
    linarith
  have hw : w ∈ rootAnnihilator i := mem_rootAnnihilator.2 fun a ha => by
    have hop := hnonneg (-a) (hneg a ha)
    rw [eval_neg_char] at hop
    exact le_antisymm (by linarith) (hnonneg a ha)
  rw [(Submodule.Quotient.mk_eq_zero _).2 hw, zero_vadd]

end KPApartmentData

local notation "actualBaseChange" F:arg M:arg H:arg =>
  (GroupScheme.baseChange (algebraBaseMap F M)).obj H

/-- Pull back a section and postcompose with a morphism out of the changed group. -/
def baseChangeSectionTransport {S U : Scheme.{u}} (b : U ⟶ S)
    {H : GroupScheme S} {J : GroupScheme U}
    (f : (GroupScheme.baseChange b).obj H ⟶ J) :
    (Over.mk (𝟙 S) ⟶ H.X) →* (Over.mk (𝟙 U) ⟶ J.X) where
  toFun g := baseChangeSectionHom b H g ≫ f.hom.hom
  map_one' := by rw [map_one, MonObj.one_comp]
  map_mul' g h := by rw [map_mul, MonObj.mul_comp]

private theorem baseChangeSectionTransport_apply {S U : Scheme.{u}} (b : U ⟶ S)
    {H : GroupScheme S} {J : GroupScheme U}
    (f : (GroupScheme.baseChange b).obj H ⟶ J) (g : Over.mk (𝟙 S) ⟶ H.X) :
    baseChangeSectionTransport b f g = baseChangeSectionHom b H g ≫ f.hom.hom :=
  rfl

private theorem groupTowerIsoOf_inv_projection
    {S T U : Scheme.{u}} (b : T ⟶ S) (c : U ⟶ T) (d : U ⟶ S) (h : c ≫ b = d)
    (H : GroupScheme S) :
    (groupTowerIsoOf b c d h H).inv.hom.hom.left ≫ pullback.fst H.X.hom d =
      pullback.fst ((GroupScheme.baseChange b).obj H).X.hom c ≫ pullback.fst H.X.hom b := by
  subst d
  rw [groupTowerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact baseChangeCompIso_inv_fst b c H

private theorem baseChangeSectionTransport_tower
    {S T U : Scheme.{u}} (b : T ⟶ S) (c : U ⟶ T) (d : U ⟶ S) (h : c ≫ b = d)
    (H : GroupScheme S)
    (f : (GroupScheme.baseChange c).obj ((GroupScheme.baseChange b).obj H) ⟶
      (GroupScheme.baseChange d).obj H)
    (hf : f.hom.hom.left ≫ pullback.fst H.X.hom d =
      pullback.fst ((GroupScheme.baseChange b).obj H).X.hom c ≫ pullback.fst H.X.hom b)
    (g : Over.mk (𝟙 S) ⟶ H.X)
    (x : Over.mk (𝟙 T) ⟶ ((GroupScheme.baseChange b).obj H).X)
    (y : Over.mk (𝟙 U) ⟶ ((GroupScheme.baseChange d).obj H).X)
    (hx : x.left ≫ pullback.fst H.X.hom b = b ≫ g.left)
    (hy : y.left ≫ pullback.fst H.X.hom d = d ≫ g.left) :
    baseChangeSectionTransport c f x = y := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [baseChangeSectionTransport_apply, Over.comp_left, Category.assoc, hf,
      ← Category.assoc, baseChangeSectionHom_fst, Category.assoc, hx, hy, ← h, Category.assoc]
  · exact (baseChangeSectionTransport c f x).w.trans y.w.symm

private theorem fieldExtend_mem_rootGroupPoints_of_iso
    {F M : Type u} [Field F] [Field M] [Algebra F M]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of M))}
    {J : GroupScheme (Spec (CommRingCat.of M))}
    (j : T.toGrp ⟶ H) (l : U.toGrp ⟶ J)
    (e : U ≅ (CommGroupScheme.baseChange (algebraBaseMap F M)).obj T)
    (f : J ≅ actualBaseChange F M H)
    (hs : (GroupScheme.baseChange (algebraBaseMap F M)).map j ≫ f.inv =
      CommGroupScheme.groupHom e.inv ≫ l)
    (χ : characterLattice T) (g : rationalPoints H) (hg : g ∈ rootGroupPoints (G := H) j χ) :
    baseChangeSectionTransport (algebraBaseMap F M) (H := H) (J := J) f.inv g ∈
      rootGroupPoints (G := J) l
      (characterLattice.congr e.symm (characterLattice.baseChange (algebraBaseMap F M) T χ)) := by
  change rationalPoints.map (H := actualBaseChange F M H) (G := J) f.inv
    (baseChangeSectionHom (algebraBaseMap F M) H g) ∈ _
  rw [← rationalExtend_eq_baseChangeSectionHom F M g]
  exact (rootGroupPoints_transport_iff e.symm f.symm hs _ _).2
    (rationalExtend_mem_rootGroupPoints j χ hg)

private theorem fieldRestrict_transport_apply
    {F M : Type u} [Field F] [Field M] [Algebra F M]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of M))}
    {J : GroupScheme (Spec (CommRingCat.of M))}
    (e : U ≅ (CommGroupScheme.baseChange (algebraBaseMap F M)).obj T)
    (f : J ≅ actualBaseChange F M H)
    (φ : RootFunctionFamily U J) (χ : characterLattice T) (g : rationalPoints H) :
    RootFunctionFamily.fieldRestrict (k := F) (RootFunctionFamily.transportEquiv e f φ) χ g =
      φ (characterLattice.congr e.symm (characterLattice.baseChange (algebraBaseMap F M) T χ))
        (baseChangeSectionTransport (algebraBaseMap F M) (H := H) (J := J) f.inv g) :=
  congrArg
    (fun x : rationalPoints (actualBaseChange F M H) =>
      φ (characterLattice.congr e.symm (characterLattice.baseChange (algebraBaseMap F M) T χ))
        (rationalPoints.map (H := actualBaseChange F M H) (G := J) f.inv x))
    (rationalExtend_eq_baseChangeSectionHom F M g)

private theorem fieldExtend_filtration_le_of_restrict
    {F M : Type u} [Field F] [Field M] [Algebra F M]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {U : CommGroupScheme (Spec (CommRingCat.of M))}
    {J : GroupScheme (Spec (CommRingCat.of M))} [IsAffineHom J.X.hom]
    (j : T.toGrp ⟶ H) [Mono j.hom.hom.left] (l : U.toGrp ⟶ J) [Mono l.hom.hom.left]
    (e : U ≅ (CommGroupScheme.baseChange (algebraBaseMap F M)).obj T)
    (f : J ≅ actualBaseChange F M H)
    (hs : (GroupScheme.baseChange (algebraBaseMap F M)).map j ≫ f.inv =
      CommGroupScheme.groupHom e.inv ≫ l)
    {φ : RootFunctionFamily T H} {ψ : RootFunctionFamily U J}
    (hφ : IsRootDatumValuation j φ) (hψ : IsRootDatumValuation l ψ)
    (hval : RootFunctionFamily.fieldRestrict (k := F) (RootFunctionFamily.transportEquiv e f ψ) = φ)
    (χ : characterLattice T) (t : ℝ) :
    hφ.filtrationSubgroup χ t ≤
      (hψ.filtrationSubgroup
        (characterLattice.congr e.symm (characterLattice.baseChange (algebraBaseMap F M) T χ))
        t).comap (baseChangeSectionTransport (algebraBaseMap F M) (H := H) (J := J) f.inv) := by
  intro g hg
  have hv := (congrArg (fun ξ : RootFunctionFamily T H => ξ χ g) hval).symm.trans
    (fieldRestrict_transport_apply e f ψ χ g)
  exact ⟨fieldExtend_mem_rootGroupPoints_of_iso j l e f hs χ g hg.1, hg.2.trans hv.le⟩

/-- Extending an original rational point through an intermediate field agrees
with extension directly to the top field. -/
theorem rationalExtendTower_rationalExtend {F M N : Type u} [Field F] [Field M] [Field N]
    [Algebra F M] [Algebra M N] [Algebra F N] [IsScalarTower F M N]
    {H : GroupScheme (Spec (CommRingCat.of F))} (g : rationalPoints H) :
    baseChangeSectionTransport (algebraBaseMap M N) (H := actualBaseChange F M H)
      (J := actualBaseChange F N H) (groupTowerIso F M N H).inv
      (rationalExtend F M H g) = rationalExtend F N H g :=
  baseChangeSectionTransport_tower (algebraBaseMap F M) (algebraBaseMap M N)
    (algebraBaseMap F N) (algebraBaseMap_comp_algebraBaseMap F M N) H
    (groupTowerIso F M N H).inv
    (groupTowerIsoOf_inv_projection (algebraBaseMap F M) (algebraBaseMap M N)
      (algebraBaseMap F N) (algebraBaseMap_comp_algebraBaseMap F M N) H)
    g (rationalExtend F M H g) (rationalExtend F N H g)
    (rationalExtend_fst F M H g) (rationalExtend_fst F N H g)

/-- A map of root filtrations that preserves the positive restriction
multipliers carries the generated depth subgroups into one another. -/
theorem torusRestrictedRootDepthSubgroup_le_comap
    {F M : Type u} [Field F] [Field M]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U V : CommGroupScheme (Spec (CommRingCat.of M))}
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {J : GroupScheme (Spec (CommRingCat.of M))} [IsAffineHom J.X.hom]
    {i : T.toGrp ⟶ H} [Mono i.hom.hom.left]
    {j : V.toGrp ⟶ J} [Mono j.hom.hom.left]
    {φ : RootFunctionFamily T H} {ψ : RootFunctionFamily V J}
    (hφ : IsRootDatumValuation i φ) (hψ : IsRootDatumValuation j ψ)
    (f : S ⟶ T) (f' : U ⟶ V) (a : characterLattice S) (a' : characterLattice U)
    (e : characterLattice T → characterLattice V)
    (q : rationalPoints H →* rationalPoints J)
    (hroot : ∀ χ ∈ relativeRoots i, e χ ∈ relativeRoots j)
    (hmul : ∀ (χ : characterLattice T) (m : ℕ), f ≫ χ = m • a → f' ≫ e χ = m • a')
    (hlevel : ∀ χ ∈ relativeRoots i, ∀ t : ℝ,
      hφ.filtrationSubgroup χ t ≤ (hψ.filtrationSubgroup (e χ) t).comap q)
    (r : ℝ) :
    torusRestrictedRootDepthSubgroup hφ f a r ≤
      (torusRestrictedRootDepthSubgroup hψ f' a' r).comap q := by
  unfold torusRestrictedRootDepthSubgroup
  refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m =>
    iSup_le fun hm => iSup_le fun heq => (hlevel χ hχ (m * r)).trans ?_
  apply Subgroup.comap_mono
  exact le_iSup_of_le (e χ)
    (le_iSup_of_le (hroot χ hχ) (le_iSup_of_le m (le_iSup_of_le hm
      (le_iSup_of_le (hmul χ m heq) le_rfl))))

namespace IntegerValuationBuildingData

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [IsGalois k K] [IsGalois k L] [FiniteDimensional k K] [FiniteDimensional k L]
  [Algebra.IsAlgebraic K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (P : GaloisCompatiblePinningData k K G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
  (hjc : IsClosedSubgroup P.inclusion)

local notation "Q" => P.extendSplittingField (L := L)
local notation "bK" => algebraBaseMap k K
local notation "bL" => algebraBaseMap k L
local notation "bKL" => algebraBaseMap K L
local notation "T_K" => (CommGroupScheme.baseChange bK).obj P.torus
local notation "S_K" => (CommGroupScheme.baseChange bK).obj B.S
local notation "G_K" => actualBaseChange k K G
local notation "G_L" => actualBaseChange k L G
local notation "j_K" => (GroupScheme.baseChange bK).map P.inclusion
local notation "j_L" => (GroupScheme.baseChange bL).map P.inclusion
local notation "j_KL" => (GroupScheme.baseChange bKL).map j_K
local notation "e_T" => torusTowerIso k K L P.torus
local notation "e_G" => groupTowerIso k K L G
local notation "extendPoints" => baseChangeSectionTransport bKL (H := G_K) (J := G_L) (e_G).inv
local notation "o_K" => henselianSplitChevalleyOrigin hv hH P
local notation "o_L" => henselianSplitChevalleyOrigin hv hH Q
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)
local notation "s_K" => (CommGroupScheme.baseChange bK).map s
local notation "s_L" => (CommGroupScheme.baseChange bL).map s
local notation "a_K" a => characterLattice.baseChange bK B.S a
local notation "a_L" a => characterLattice.baseChange bL B.S a
local notation "extendChar" χ:arg =>
  characterLattice.congr (e_T).symm (characterLattice.baseChange bKL T_K χ)

private local instance smallTorusMono : Mono (j_K).hom.hom.left :=
  P.isMaximalTorus_baseChange.2.1.mono

private local instance largeTorusMono : Mono (j_L).hom.hom.left :=
  (Q).isMaximalTorus_baseChange.2.1.mono

omit [IsGalois k K] [FiniteDimensional k K] in
private theorem baseChangeCentralizerFactor :
    CommGroupScheme.groupHom s_K ≫ j_K = (GroupScheme.baseChange bK).map B.i := by
  change (GroupScheme.baseChange bK).map (torusCentralizerFactor B.i hj) ≫ j_K = _
  rw [← Functor.map_comp, torusCentralizerFactor_comp]

omit [IsGalois k K] [IsGalois k L] [FiniteDimensional k K] [FiniteDimensional k L]
  [Algebra.IsAlgebraic K L] in
private theorem inverseTowerSquare :
    j_KL ≫ (e_G).inv = CommGroupScheme.groupHom (e_T).inv ≫ j_L := by
  simp only [baseChange_map_eq_groupTowerIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

omit [IsGalois k K] [IsGalois k L] [FiniteDimensional k K] [FiniteDimensional k L]
  [Algebra.IsAlgebraic K L] in
private theorem restrictionMultiplier (a : characterLattice B.S) (χ : characterLattice T_K)
    (m : ℕ) (hm : s_K ≫ χ = m • a_K a) :
    s_L ≫ extendChar χ = m • a_L a := by
  apply (characterTowerEquiv k K L B.S).injective
  change characterTowerEquiv k K L B.S
    (s_L ≫ (characterTowerEquiv k K L P.torus).symm
      (characterLattice.baseChange bKL T_K χ)) = _
  rw [characterTowerEquiv_comp, LinearEquiv.apply_symm_apply]
  have hsmul : characterTowerEquiv k K L B.S (m • a_L a) =
      m • characterTowerEquiv k K L B.S (a_L a) :=
    (characterTowerEquiv k K L B.S).toLinearMap.toAddMonoidHom.map_nsmul m (a_L a)
  have ha :
      characterTowerEquiv k K L B.S (a_L a) = characterLattice.baseChange bKL S_K (a_K a) :=
    (Descent.characterBaseChange_tower bK bKL bL
      (algebraBaseMap_comp_algebraBaseMap k K L) B.S a).symm
  rw [hsmul, ha, ← characterLattice.baseChange_precomp, hm,
    map_nsmul (characterLattice.baseChange bKL S_K)]

omit [IsGalois k K] [IsGalois k L] [FiniteDimensional k K] [FiniteDimensional k L]
  [Algebra.IsAlgebraic K L] in
private theorem extendSplitRoot {χ : characterLattice T_K} (hχ : χ ∈ relativeRoots j_K) :
    extendChar χ ∈ relativeRoots j_L := by
  let : Smooth (G_K).X.hom := P.pinning.isConnectedReductive.smooth
  exact (roots_mem_of_transport_iff (e_T).symm (e_G).symm (inverseTowerSquare P)
    (characterLattice.baseChange bKL T_K χ)).2
    ((mem_roots_baseChange_iff (K := L) G_K T_K P.isSplitTorus_baseChange j_K χ).2 hχ)

omit [FiniteDimensional k K] [FiniteDimensional k L] in
private theorem extendSplitFiltration (χ : characterLattice T_K) (t : ℝ) :
    (o_K).isValuation.filtrationSubgroup χ t ≤
      ((o_L).isValuation.filtrationSubgroup (extendChar χ) t).comap
        extendPoints :=
  fieldExtend_filtration_le_of_restrict (F := K) (M := L)
    (T := T_K) (U := (CommGroupScheme.baseChange bL).obj P.torus) (H := G_K) (J := G_L)
    j_K j_L e_T e_G (inverseTowerSquare P) (o_K).isValuation (o_L).isValuation
    (henselianSplitChevalleyOrigin_fieldRestrict (L := L) hv hH P) χ t

set_option maxHeartbeats 500000 in
omit [FiniteDimensional k K] [FiniteDimensional k L] in
private theorem splitDepth_le (a : characterLattice B.S) (r : ℝ) :
    torusRestrictedRootDepthSubgroup (o_K).isValuation s_K (a_K a) r ≤
      (torusRestrictedRootDepthSubgroup (o_L).isValuation s_L (a_L a) r).comap
        extendPoints :=
  torusRestrictedRootDepthSubgroup_le_comap (o_K).isValuation (o_L).isValuation
    s_K s_L (a_K a) (a_L a) (fun χ => extendChar χ) extendPoints
    (fun _ => extendSplitRoot (L := L) P) (restrictionMultiplier (L := L) B P hj a)
    (fun χ _ t => extendSplitFiltration (L := L) hv hH P χ t) r

/-- The finite root levels of the relative Chevalley point are pullbacks of the
subgroups generated by the upper split root levels. -/
theorem chevalleyPoint_filtration (a : characterLattice B.S) (ha : a ∈ relativeRoots B.i)
    (r : ℝ) :
    B.apartment.filtration (B.chevalleyPoint hv hH P hj hjc) a r =
      torusFieldRestrictedRootDepthSubgroup (o_K).isValuation s_K a r := by
  apply SetLike.coe_injective
  let : Smooth G.X.hom := B.isConnectedReductive.smooth
  change rootFiltration B.i (B.chevalleyRootFunctionFamily hv hH P hj) a r = _
  unfold chevalleyRootFunctionFamily
  exact rootFiltration_torusFieldRestrictedRootFunctionFamily B.i
    B.isMaximalSplitTorus.isSplitSubtorus.1 P.isSplitTorus_baseChange _
    (o_K).isValuation s_K (baseChangeCentralizerFactor B P hj) a ha r

private theorem relativeOriginFiltration_le (a : characterLattice B.S)
    (ha : a ∈ relativeRoots B.i) (r : ℝ) :
    B.apartment.filtration (B.chevalleyPoint hv hH P hj hjc) a r ≤
      B.apartment.filtration (B.chevalleyPoint hv hH Q hj hjc) a r := by
  refine (le_of_eq (B.chevalleyPoint_filtration hv hH P hj hjc a ha r)).trans
    ((?_ : torusFieldRestrictedRootDepthSubgroup (o_K).isValuation s_K a r ≤
      torusFieldRestrictedRootDepthSubgroup (o_L).isValuation s_L a r).trans
      (le_of_eq (B.chevalleyPoint_filtration (K := L) hv hH Q hj hjc a ha r).symm))
  intro g hg
  change rationalExtend k L G g ∈ torusRestrictedRootDepthSubgroup (o_L).isValuation s_L (a_L a) r
  rw [← rationalExtendTower_rationalExtend (M := K) g]
  exact splitDepth_le (L := L) hv hH B P hj a r hg

/-- Extending the splitting field of a compatible pinning preserves the relative
Chevalley point of the original apartment. -/
theorem chevalleyPoint_extendSplittingField :
    B.chevalleyPoint hv hH P hj hjc = B.chevalleyPoint hv hH Q hj hjc := by
  apply KPApartmentData.eq_of_filtration_le
  · intro a ha
    exact KPApartmentData.neg_mem_relativeRoots_of_rankOne B.isMaximalSplitTorus.isSplitSubtorus.1
      (rootRankOneFactorization k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus)
      (B.chevalleyPoint hv hH P hj hjc) ha
  · exact relativeOriginFiltration_le (L := L) hv hH B P hj hjc

end IntegerValuationBuildingData

end Langlands.Geometry.Building
