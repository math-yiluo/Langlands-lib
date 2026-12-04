import Langlands.Geometry.Building.TowerGaloisTransport
import Langlands.Geometry.Building.PinnedGaloisBuildingExtension
import Langlands.Geometry.Building.HenselianNormalizedTower
import Langlands.Geometry.Building.RootFixerExchange
import Langlands.GroupScheme.Rational.GaloisCompatiblePinningTower
import Langlands.GroupScheme.Rational.LargestSplitBaseChange
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.SimplyConnected.SpecialLinearTitsCocycleRestriction
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice

/-! # Scalar extension of the building of a quasi-split group along a finite separable
extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

/-! ### Rigidity of apartment points -/

namespace KPApartmentData

variable {F : Type u} [Field F] {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {H : GroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H}
  [Mono j.hom.hom.left] [IsAffineHom H.X.hom] {order : Fˣ → ℝ}

/-- **Rigidity from spanning characters.** Two points of an apartment are equal when, for
each character of a set whose integral span contains every root, they take the same finite
value at some rational point. -/
theorem eq_of_value_eq_of_span (A : KPApartmentData j order) (x y : A.Apartment)
    (s : Set (characterLattice S))
    (hs : ∀ ψ ∈ relativeRoots j, ψ ∈ Submodule.span ℤ s)
    (hval : ∀ χ ∈ s, ∃ g : rationalPoints H, x.val χ g = y.val χ g ∧ y.val χ g ≠ ⊤) :
    x = y := by
  obtain ⟨w, rfl⟩ := exists_mk_vadd_eq y x
  have hzero : ∀ χ ∈ s, eval S χ w = 0 := by
    intro χ hχ
    obtain ⟨g, hg, hfin⟩ := hval χ hχ
    rw [val_mk_vadd_apply] at hg
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hfin
    rw [← hr, ← WithTop.coe_add, WithTop.coe_inj] at hg
    linarith
  let L : characterLattice S →+ ℝ :=
    AddMonoidHom.mk' (fun χ => eval S χ w) (by
      intro χ ψ
      simp only [eval_eq_pair, TensorProduct.tmul_add, map_add, LinearMap.add_apply])
  have hle : Submodule.span ℤ s ≤ LinearMap.ker L.toIntLinearMap := by
    rw [Submodule.span_le]
    intro χ hχ
    exact hzero χ hχ
  have hmem : w ∈ rootAnnihilator j := by
    rw [mem_rootAnnihilator]
    intro ψ hψ
    exact hle (hs ψ hψ)
  rw [(Submodule.Quotient.mk_eq_zero _).2 hmem, zero_vadd]

end KPApartmentData

end Langlands.Geometry.Building

namespace Langlands.GroupScheme

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

/-- The roots of an inclusion `j` of a torus `S` lie in the integral span of the simple roots
of a split pinning whose torus is identified with `S` compatibly with the inclusions. -/
theorem SplitPinning.mem_span_simpleRoots_of_torusIso {F : Type u} [Field F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom] (p : SplitPinning H)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {j : S.toGrp ⟶ H} (eS : p.torus ≅ S)
    (h : p.inclusion = CommGroupScheme.groupHom eS.hom ≫ j) (ψ : characterLattice S)
    (hψ : ψ ∈ relativeRoots j) :
    ψ ∈ Submodule.span ℤ
      (Set.range fun a : p.base.support => characterLattice.congr eS (p.rootDatum.root a)) := by
  have hR := p.isRootDatum.torusTransport eS (CategoryTheory.Iso.refl H)
    (by rw [CategoryTheory.Iso.refl_hom, Category.comp_id, h])
  have hψ' : ψ ∈ Set.range (torusTransportRootDatum eS p.rootDatum).root := by
    rw [hR.2.1]
    exact hψ
  obtain ⟨r, rfl⟩ := hψ'
  rw [torusTransportRootDatum_root]
  have hmem := Submodule.apply_mem_span_image_of_mem_span
    (characterLattice.congr eS).toAddMonoidHom.toIntLinearMap (p.base.root_mem_span_int r)
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨⟨b, hb⟩, rfl⟩

section CocharacterTower

variable (k E K : Type u) [Field k] [Field E] [Field K]
  [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K]

private theorem gmTower :
    (Gm.commBaseChangeIso (algebraBaseMap k K)).inv ≫
        (torusTowerIso k E K (Gm (Spec (CommRingCat.of k)))).hom =
      (Gm.commBaseChangeIso (algebraBaseMap E K)).inv ≫
        (CommGroupScheme.baseChange (algebraBaseMap E K)).map
          (Gm.commBaseChangeIso (algebraBaseMap k E)).inv := by
  have hG := StarActionFiniteStage.towerCharacterOf_baseChange (algebraBaseMap k E)
    (algebraBaseMap E K) (algebraBaseMap k K) (algebraBaseMap_comp_algebraBaseMap k E K)
    (Gm (Spec (CommRingCat.of k))) (𝟙 (Gm (Spec (CommRingCat.of k))))
  simp only [StarActionFiniteStage.towerCharacterOf, characterLattice.baseChange_apply,
    CategoryTheory.Functor.map_id, Category.id_comp] at hG
  change (torusTowerIso k E K (Gm (Spec (CommRingCat.of k)))).hom ≫
      ((CommGroupScheme.baseChange (algebraBaseMap E K)).map
        (Gm.commBaseChangeIso (algebraBaseMap k E)).hom ≫
        (Gm.commBaseChangeIso (algebraBaseMap E K)).hom) =
      (Gm.commBaseChangeIso (algebraBaseMap k K)).hom at hG
  rw [Iso.inv_comp_eq, ← hG, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Cocharacters along a field tower.** For `k ⊆ E ⊆ K` and a cocharacter `ν` of a commutative
group scheme `T` over `k`, base change to `K` followed by the tower isomorphism
`T_K ≅ (T_E)_K` is the base change to `E` followed by the base change to `K`. -/
theorem cocharacterLattice.baseChange_comp_torusTowerIso
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (ν : cocharacterLattice T) :
    cocharacterLattice.baseChange (algebraBaseMap k K) T ν ≫ (torusTowerIso k E K T).hom =
      cocharacterLattice.baseChange (algebraBaseMap E K) _
        (cocharacterLattice.baseChange (algebraBaseMap k E) T ν) := by
  change ((Gm.commBaseChangeIso (algebraBaseMap k K)).inv ≫
      (CommGroupScheme.baseChange (algebraBaseMap k K)).map ν) ≫ (torusTowerIso k E K T).hom =
    (Gm.commBaseChangeIso (algebraBaseMap E K)).inv ≫
      (CommGroupScheme.baseChange (algebraBaseMap E K)).map
        ((Gm.commBaseChangeIso (algebraBaseMap k E)).inv ≫
          (CommGroupScheme.baseChange (algebraBaseMap k E)).map ν)
  rw [Category.assoc, torusTowerIso_hom_naturality, ← Category.assoc, gmTower, Functor.map_comp,
    Category.assoc]

end CocharacterTower

/-! ### The restricted pinning presented along the base change comparison -/

/-- Galois compatibility of the root vectors of a pinning transported along an isomorphism
depends only on the forward morphism of the isomorphism. -/
theorem SplitPinning.rootVectorsGaloisCompatible_mapGroupIso_of_hom_eq {k' F' : Type u}
    [Field k'] [Field F'] [Algebra k' F'] {G' : GroupScheme (Spec (CommRingCat.of k'))}
    [IsAffineHom G'.X.hom] {H : GroupScheme (Spec (CommRingCat.of F'))} [IsAffineHom H.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k' F')).obj G').X.hom]
    (p : SplitPinning H) (φ ψ : H ≅ (GroupScheme.baseChange (algebraBaseMap k' F')).obj G')
    (h : φ.hom = ψ.hom) (ρ : (F' ≃ₐ[k'] F') →* Equiv.Perm p.base.support)
    (hφ : SplitPinning.RootVectorsGaloisCompatible k' F' (p.mapGroupIso φ)
      (p.mapGroupIsoAction φ ρ)) :
    SplitPinning.RootVectorsGaloisCompatible k' F' (p.mapGroupIso ψ)
      (p.mapGroupIsoAction ψ ρ) := by
  obtain rfl : φ = ψ := Iso.ext h
  exact hφ

section BaseChangeTower

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

namespace GaloisCompatiblePinningData

local notation "fB" => Iso.symm (towerBaseChangeIso k ℓ K G)

variable (ℓ) in
/-- The split pinning of `(G ×ₖ ℓ) ×_ℓ K` carried from that of `G ×ₖ K` by the inverse of
the base change comparison `towerBaseChangeIso`. -/
abbrev baseChangeTowerPinning :
    SplitPinning ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (baseChanged k ℓ G)) :=
  @SplitPinning.mapGroupIso K _ (baseChanged k K G)
    ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (baseChanged k ℓ G)) _ _ P.pinning fB

variable (ℓ) in
/-- The Galois action on the simple roots, restricted to `Aut_ℓ(K)`. -/
abbrev baseChangeTowerAction :
    (K ≃ₐ[ℓ] K) →* Equiv.Perm (P.baseChangeTowerPinning ℓ).base.support :=
  SplitPinning.mapGroupIsoAction (H := baseChanged k K G)
    (H' := (GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (baseChanged k ℓ G)) P.pinning fB
    (P.action.comp (AlgEquiv.restrictScalarsHom k))

variable (ℓ) in
/-- The normalized simple-root maps carried by the inverse base change comparison. -/
abbrev baseChangeTowerRootMaps : (P.baseChangeTowerPinning ℓ).NormalizedSimpleRootParametrizations :=
  fun a => @SplitPinning.NormalizedRootParametrization.mapGroupIso K _ (baseChanged k K G)
    ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (baseChanged k ℓ G)) _ _ P.pinning fB a
    (P.rootMaps a)

variable (ℓ) in
theorem baseChangeTower_inclusion_eq :
    (P.baseChangeTowerPinning ℓ).inclusion =
      CommGroupScheme.groupHom (P.towerTorusIso ℓ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap ℓ K)).map
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) := by
  change P.pinning.inclusion ≫ (fB).hom = _
  rw [P.inclusion_eq, Category.assoc, towerBaseChangeIso_square, Iso.trans_hom,
    ← Category.assoc]
  rfl

variable (ℓ) in
theorem baseChangeTower_action_root (σ : K ≃ₐ[ℓ] K)
    (a : (P.baseChangeTowerPinning ℓ).base.support) :
    characterLattice.congr (P.towerTorusIso ℓ)
        ((P.baseChangeTowerPinning ℓ).rootDatum.root (P.baseChangeTowerAction ℓ σ a)) =
      characterLattice.galoisRepresentation ℓ K
        ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) σ
        (characterLattice.congr (P.towerTorusIso ℓ)
          ((P.baseChangeTowerPinning ℓ).rootDatum.root a)) := by
  change characterLattice.congr (P.torusIso ≪≫ torusTowerIso k ℓ K P.torus)
      (P.pinning.rootDatum.root (P.action (σ.restrictScalars k) a).1) =
    characterLattice.galoisRepresentation ℓ K _ σ
      (characterLattice.congr (P.torusIso ≪≫ torusTowerIso k ℓ K P.torus)
        (P.pinning.rootDatum.root a.1))
  rw [characterLattice.congr_trans, characterLattice.congr_trans, P.action_root]
  exact characterTowerEquiv_galoisRepresentation k ℓ K P.torus σ _

variable (ℓ) in
theorem baseChangeTower_rootVectors_compatible :
    SplitPinning.RootVectorsGaloisCompatible ℓ K (G := baseChanged k ℓ G)
      (P.baseChangeTowerPinning ℓ) (P.baseChangeTowerAction ℓ) :=
  SplitPinning.rootVectorsGaloisCompatible_mapGroupIso_of_hom_eq (k' := ℓ) (F' := K)
    (G' := baseChanged k ℓ G) (H := baseChanged k K G) P.pinning
    (groupTowerIso k ℓ K G) fB
    ((groupTowerIso_hom_eq_towerBaseChangeIso_inv k ℓ K G).trans (Iso.symm_hom _).symm)
    (P.action.comp (AlgEquiv.restrictScalarsHom k)) (P.tower_rootVectors_compatible ℓ)

variable (ℓ) in
theorem baseChangeTower_rootMaps_compatible :
    SplitPinning.RootMapsGaloisCompatible ℓ K (G := baseChanged k ℓ G)
      (P.baseChangeTowerPinning ℓ) (P.baseChangeTowerRootMaps ℓ) (P.baseChangeTowerAction ℓ) :=
  SplitPinning.rootMapsGaloisCompatible_of_rootVectors ℓ K (G := baseChanged k ℓ G)
    (P.baseChangeTowerPinning ℓ) (T := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)
    (P.towerTorusIso ℓ) (P.baseChangeTower_inclusion_eq ℓ) (P.baseChangeTowerAction ℓ)
    (P.baseChangeTower_action_root ℓ) (P.baseChangeTower_rootVectors_compatible ℓ)
    (P.baseChangeTowerRootMaps ℓ)

variable (ℓ) in
/-- **The restricted pinning along the base change comparison.** The Galois-compatible
pinning `P.tower ℓ` of `G ×ₖ ℓ`, with its split pinning and simple-root maps carried by the
inverse of `towerBaseChangeIso k ℓ K G` instead of `groupTowerIso k ℓ K G`. The two
isomorphisms have the same forward morphism (`groupTowerIso_hom_eq_towerBaseChangeIso_inv`). -/
def baseChangeTower : GaloisCompatiblePinningData ℓ K (baseChanged k ℓ G) where
  pinning := P.baseChangeTowerPinning ℓ
  torus := (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus
  inclusion := (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion
  torusIso := P.towerTorusIso ℓ
  inclusion_eq := P.baseChangeTower_inclusion_eq ℓ
  action := P.baseChangeTowerAction ℓ
  action_root := P.baseChangeTower_action_root ℓ
  rootVectors_compatible := P.baseChangeTower_rootVectors_compatible ℓ
  rootMaps := P.baseChangeTowerRootMaps ℓ
  rootMaps_compatible := P.baseChangeTower_rootMaps_compatible ℓ

end GaloisCompatiblePinningData

end BaseChangeTower

end Langlands.GroupScheme

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

/-! ### The pinned extension and its Chevalley point -/

section PinnedOrigin

variable {k₀ K₀ : Type u} [Field k₀] [Field K₀] [Algebra k₀ K₀] [IsGalois k₀ K₀]
  [FiniteDimensional k₀ K₀]
  {G₀ : GroupScheme (Spec (CommRingCat.of k₀))} [IsAffineHom G₀.X.hom]
  {v₀ : Valuation k₀ (WithZero (Multiplicative ℤ))} (hv₀ : Function.Surjective v₀)
  (hH₀ : HenselianLocalRing v₀.valuationSubring) (P₀ : GaloisCompatiblePinningData k₀ K₀ G₀)

private instance pinnedOriginMono :
    Mono ((GroupScheme.baseChange (algebraBaseMap k₀ K₀)).map P₀.inclusion).hom.hom.left := by
  let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k₀ K₀)).map
    P₀.inclusion).hom.hom.left := P₀.isMaximalTorus_baseChange.2.1
  infer_instance

/-- The normalized split unadjusted point takes the value `0` at the unit point of every
simple-root map of the pinning. -/
theorem normalizedSplitChevalleyOrigin_unitPoint (a : P₀.pinning.base.support) :
    (normalizedSplitChevalleyOrigin hv₀ hH₀ P₀).val
        (characterLattice.congr P₀.torusIso (P₀.pinning.rootDatum.root a))
        (P₀.rootMaps a).unitPoint = 0 := by
  unfold normalizedSplitChevalleyOrigin
  rw [P₀.chevalleyOrigin_value, SplitPinning.NormalizedRootParametrization.unitPoint,
    SplitPinning.chevalleyApartmentOrigin_normalizedRootValue, AddValuation.map_one]

namespace IntegerValuationBuildingData

variable [Smooth G₀.X.hom] [LocallyOfFiniteType G₀.X.hom] (B₀ : IntegerValuationBuildingData v₀ G₀)
  (hj₀ : (torusCentralizer B₀.i).IsRepresentedBy P₀.inclusion)
  (hjc₀ : IsClosedSubgroup P₀.inclusion)

omit [Smooth G₀.X.hom] in
/-- The pinned apartment chart sends the descended unadjusted point to the normalized split
unadjusted point. -/
theorem pinnedApartmentExtension_chevalleyPoint :
    B₀.pinnedApartmentExtension hv₀ hH₀ P₀ hj₀ hjc₀ (B₀.chevalleyPoint hv₀ hH₀ P₀ hj₀ hjc₀) =
      normalizedSplitChevalleyOrigin hv₀ hH₀ P₀ := by
  let : IsAffineHom P₀.torus.toGrp.X.hom := hjc₀.isAffineHom
  exact splitApartmentExtension_origin ..

omit [Smooth G₀.X.hom] in
/-- On real cocharacter representatives the pinned apartment chart has the ramification
index times `scalarExtensionDirection` as its derivative. -/
theorem pinnedApartmentExtension_mk_vadd (x : B₀.Apartment) (v : V B₀.S) :
    B₀.pinnedApartmentExtension hv₀ hH₀ P₀ hj₀ hjc₀ ((rootAnnihilator B₀.i).mkQ v +ᵥ x) =
      (rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap k₀ K₀)).map P₀.inclusion)).mkQ
          ((henselianRamificationIndex hv₀ hH₀ K₀ : ℝ) •
            scalarExtensionDirection K₀
              (Additive.ofMul (torusCentralizerFactor B₀.i hj₀) : B₀.S ⟶ P₀.torus) v) +ᵥ
        B₀.pinnedApartmentExtension hv₀ hH₀ P₀ hj₀ hjc₀ x := by
  let : IsAffineHom P₀.torus.toGrp.X.hom := hjc₀.isAffineHom
  exact splitApartmentExtension_mk_vadd ..

include hj₀ hjc₀ in
/-- `exists_pinnedExtension_of_eq` with the image of the Chevalley point: on any apartment
class of the split torus at a valuation equal to the normalized prolonged valuation, the
apartment chart of the embedding sends the Chevalley point to a point with the values of
the normalized split unadjusted point. -/
theorem exists_pinnedExtension_of_eq_chevalleyPoint
    (w : Valuation K₀ (WithZero (Multiplicative ℤ)))
    (hw : henselianExtensionValuation hv₀ hH₀ K₀ = w)
    (A : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k₀ K₀)).obj P₀.torus)
      ((GroupScheme.baseChange (algebraBaseMap k₀ K₀)).map P₀.inclusion)
      (IntegerValuation.order w)) :
    ∃ (H : B₀.ReducedBuilding ↪ A.ReducedBuilding) (β : B₀.Apartment → A.Apartment),
      (∀ (g : rationalPoints G₀) (x : B₀.ReducedBuilding),
        H (g • x) = rationalExtend k₀ K₀ G₀ g • H x) ∧
      (∀ x : B₀.Apartment, H (B₀.apartmentMap x) = A.apartmentMap (β x)) ∧
      Set.range β = {y | ∀ σ : K₀ ≃ₐ[k₀] K₀,
        RootFunctionFamily.galoisAction k₀ K₀ P₀.torus G₀ σ y.val = y.val} ∧
      (β (B₀.chevalleyPoint hv₀ hH₀ P₀ hj₀ hjc₀)).val =
        (normalizedSplitChevalleyOrigin hv₀ hH₀ P₀).val ∧
      ∀ v : V B₀.S, (β ((rootAnnihilator B₀.i).mkQ v +ᵥ B₀.chevalleyPoint hv₀ hH₀ P₀ hj₀ hjc₀)).val =
        ((henselianRamificationIndex hv₀ hH₀ K₀ : ℝ) •
            scalarExtensionDirection K₀
              (Additive.ofMul (torusCentralizerFactor B₀.i hj₀) : B₀.S ⟶ P₀.torus) v) +ᵥ
          (normalizedSplitChevalleyOrigin hv₀ hH₀ P₀).val := by
  subst hw
  have hadd (x y : K₀ˣ) :
      IntegerValuation.order (henselianExtensionValuation hv₀ hH₀ K₀) (x * y) =
        IntegerValuation.order (henselianExtensionValuation hv₀ hH₀ K₀) x +
          IntegerValuation.order (henselianExtensionValuation hv₀ hH₀ K₀) y := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  have hA : A = normalizedSplitChevalleyApartment hv₀ hH₀ P₀ :=
    A.eq_of_isMaximalTorus_of_isSplitTorus P₀.pinning.isConnectedReductive
      P₀.isSplitTorus_baseChange P₀.isMaximalTorus_baseChange hadd _
  subst hA
  exact ⟨B₀.pinnedGaloisBuildingExtension hv₀ hH₀ P₀ hj₀ hjc₀,
    B₀.pinnedApartmentExtension hv₀ hH₀ P₀ hj₀ hjc₀,
    B₀.pinnedGaloisBuildingExtension_smul hv₀ hH₀ P₀ hj₀ hjc₀,
    B₀.pinnedGaloisBuildingExtension_apartment hv₀ hH₀ P₀ hj₀ hjc₀,
    B₀.range_pinnedApartmentExtension hv₀ hH₀ P₀ hj₀ hjc₀,
    by rw [B₀.pinnedApartmentExtension_chevalleyPoint hv₀ hH₀ P₀ hj₀ hjc₀],
    fun v => by
      rw [B₀.pinnedApartmentExtension_mk_vadd hv₀ hH₀ P₀ hj₀ hjc₀,
        B₀.pinnedApartmentExtension_chevalleyPoint hv₀ hH₀ P₀ hj₀ hjc₀]
      exact KPApartmentData.val_mk_vadd _ _⟩

end IntegerValuationBuildingData

end PinnedOrigin

/-- The maximal split torus of building data is a split torus. -/
private theorem IntegerValuationBuildingData.sourceSplitTorus {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
    [LocallyOfFiniteType G.X.hom] {v : Valuation k (WithZero (Multiplicative ℤ))}
    (B : IntegerValuationBuildingData v G) : IsSplitTorus B.S.toGrp :=
  B.isMaximalSplitTorus.isSplitSubtorus.1

/-! ### The extension through a splitting field -/

section FiniteSeparable

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

private instance finiteSeparableSourceSmooth : Smooth (baseChanged k ℓ G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance finiteSeparableSourceFiniteType :
    LocallyOfFiniteType (baseChanged k ℓ G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

omit [FiniteDimensional k K] [IsGalois k K] [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hj in
private theorem centralizerOfFactor :
    (torusCentralizer (torusCentralizerFactor B.i hj ≫ P.inclusion)).IsRepresentedBy
      P.inclusion := by
  rw [torusCentralizerFactor_comp]
  exact hj

omit [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hj ha hCa in
/-- The base-changed inclusion of the restricted pinning represents the centralizer of the
maximal split torus of `C`. -/
theorem baseChangeTower_represents :
    (torusCentralizer C.i).IsRepresentedBy (P.baseChangeTower ℓ).inclusion :=
  hCa ▸ ha.torusCentralizer_baseChange_isRepresentedBy
    B.isMaximalSplitTorus.isSplitSubtorus.1 (torusCentralizerFactor B.i hj) P.inclusion
    (centralizerOfFactor P B hj)

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
include hjc in
/-- The base-changed inclusion of the restricted pinning is a closed subgroup. -/
theorem baseChangeTower_isClosedSubgroup : IsClosedSubgroup (P.baseChangeTower ℓ).inclusion :=
  hjc.baseChange (algebraBaseMap k ℓ)

local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "D" => normalizedSplitChevalleyApartment hv hH P
local notation "e" => torusTowerIso k ℓ K P.torus
local notation "f" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "hsq" => towerBaseChangeIso_square k ℓ K P.inclusion
local notation "hjℓ" => baseChangeTower_represents hv hH P B hj C a ha hCa
local notation "hjcℓ" => baseChangeTower_isClosedSubgroup (ℓ := ℓ) P hjc
local notation "Pℓ" => GaloisCompatiblePinningData.baseChangeTower ℓ P
local notation "hSB" => IntegerValuationBuildingData.sourceSplitTorus B

omit [IsScalarTower k ℓ K] [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K]
  [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
set_option synthInstance.maxHeartbeats 400000 in
include hjc in
private theorem towerIteratedMono :
    Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left := by
  let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left :=
    (hjc.baseChange (algebraBaseMap k ℓ)).baseChange (algebraBaseMap ℓ K)
  infer_instance

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] in
private theorem pinnedChart_fixed (x : B.Apartment) (σ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K P.torus G σ
        (B.pinnedApartmentExtension hv hH P hj hjc x).val =
      (B.pinnedApartmentExtension hv hH P hj hjc x).val := by
  have hx : B.pinnedApartmentExtension hv hH P hj hjc x ∈
      Set.range (B.pinnedApartmentExtension hv hH P hj hjc) := Set.mem_range_self x
  rw [B.range_pinnedApartmentExtension hv hH P hj hjc] at hx
  exact hx σ

include B hj hjc a ha hCa in
/-- The split map from the building of `G ×ₖ ℓ` into the transport, along the field tower,
of the normalized split apartment of `P`, with its apartment chart. The chart sends the
Chevalley point of the restricted pinning to a point with the values of its normalized
split unadjusted point. -/
private theorem exists_iteratedSplitMap
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left] :
    ∃ (H : C.ReducedBuilding ↪ ((D).transport e f hsq).ReducedBuilding)
      (β : C.Apartment → ((D).transport e f hsq).Apartment),
      (∀ (g : rationalPoints (baseChanged k ℓ G)) (x : C.ReducedBuilding),
        H (g • x) = rationalExtend ℓ K (baseChanged k ℓ G) g • H x) ∧
      (∀ y : C.Apartment, H (C.apartmentMap y) = ((D).transport e f hsq).apartmentMap (β y)) ∧
      Set.range β = {y | ∀ σ : K ≃ₐ[ℓ] K,
        RootFunctionFamily.galoisAction ℓ K
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) (baseChanged k ℓ G)
          σ y.val = y.val} ∧
      (β (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val =
        (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val ∧
      ∀ v : V C.S, (β ((rootAnnihilator C.i).mkQ v +ᵥ C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val =
        ((henselianRamificationIndex hvℓ hHℓ K : ℝ) •
            scalarExtensionDirection K
              (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus) v) +ᵥ
          (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val :=
  C.exists_pinnedExtension_of_eq_chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ _
    (henselianExtensionValuation_normalized_tower hv hH ℓ K) _

local notation "Hm" => Classical.choose (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa)
local notation "βm" => Classical.choose (Classical.choose_spec
  (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))

/-- The scalar extension of the building of the quasi-split group `G` to the finite
separable extension `ℓ/k`, through the finite Galois extension `K` that splits the
centralizer torus. -/
def quasiSplitFiniteSeparableExtension : FiniteSeparableBuildingExtension B ℓ :=
  haveI := towerIteratedMono (ℓ := ℓ) P hjc
  scalarExtensionThroughIteratedSplitTower (k := k) (ℓ := ℓ) (K := K) hv hH B P.inclusion C D
    (B.pinnedGaloisBuildingExtension hv hH P hj hjc) Hm
    (B.pinnedApartmentExtension hv hH P hj hjc) βm
    (B.pinnedGaloisBuildingExtension_smul hv hH P hj hjc)
    (Classical.choose_spec (Classical.choose_spec
      (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))).1
    (B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc)
    (Classical.choose_spec (Classical.choose_spec
      (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))).2.1
    (pinnedChart_fixed hv hH P B hj hjc)
    (Classical.choose_spec (Classical.choose_spec
      (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))).2.2.1

local notation "θ" => quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa

private theorem iteratedSplitMap_comp
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left]
    (x : B.ReducedBuilding) :
    Hm ((θ).embedding x) =
      (D).reducedBuildingTransportEquiv e f hsq (B.pinnedGaloisBuildingExtension hv hH P hj hjc x) := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))
  exact scalarExtensionThroughIteratedSplitTower_comp (k := k) (ℓ := ℓ) (K := K) hv hH B
    P.inclusion C D (B.pinnedGaloisBuildingExtension hv hH P hj hjc) Hm
    (B.pinnedApartmentExtension hv hH P hj hjc) βm
    (B.pinnedGaloisBuildingExtension_smul hv hH P hj hjc) hspec.1
    (B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc) hspec.2.1
    (pinnedChart_fixed hv hH P B hj hjc) hspec.2.2.1 x

/-- The extension maps the apartment of the maximal split torus of `B` into the apartment
of the maximal split torus of `C`. -/
theorem quasiSplitFiniteSeparableExtension_apartmentMap (x : B.Apartment) :
    ∃ y : C.Apartment, (θ).embedding (B.apartmentMap x) = C.apartmentMap y := by
  have := towerIteratedMono (ℓ := ℓ) P hjc
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))
  have hmem : (D).apartmentTransportEquiv e f hsq (B.pinnedApartmentExtension hv hH P hj hjc x) ∈
      Set.range βm := by
    rw [hspec.2.2.1]
    intro σ
    rw [KPApartmentData.apartmentTransportEquiv_val]
    exact (RootFunctionFamily.galoisAction_tower_fixed_iff k ℓ K P.torus G σ _).mpr
      (pinnedChart_fixed hv hH P B hj hjc x (σ.restrictScalars k))
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y, (Hm).injective ?_⟩
  rw [iteratedSplitMap_comp, B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc,
    KPApartmentData.reducedBuildingTransportEquiv_apartmentMap, hspec.2.1, hy]

/-- Evaluation of a root-function family, with the group as an explicit argument. -/
private def rootFunctionValue {F : Type u} [Field F] {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (H : GroupScheme (Spec (CommRingCat.of F))) (r : RootFunctionFamily S H)
    (χ : characterLattice S) (g : rationalPoints H) : WithTop ℝ :=
  r χ g

omit [Algebra.IsSeparable k ℓ] [FiniteDimensional k ℓ] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The transported normalized split unadjusted point over `k` takes the value `0` at the
unit points of the simple-root maps of the restricted pinning. -/
private theorem transportedOrigin_unitPoint
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left]
    (b : (Pℓ).pinning.base.support) :
    ((D).apartmentTransportEquiv e f hsq (normalizedSplitChevalleyOrigin hv hH P)).val
        (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
        ((Pℓ).rootMaps b).unitPoint = 0 := by
  have hχ : characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b) =
      characterLattice.congr e (characterLattice.congr P.torusIso (P.pinning.rootDatum.root b.1)) :=
    characterLattice.congr_trans P.torusIso e _
  have hu := (rfl : ((Pℓ).rootMaps b).unitPoint =
      @SplitPinning.NormalizedRootParametrization.unitPoint K _
        (baseChanged ℓ K (baseChanged k ℓ G))
        (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G))
        (@SplitPinning.mapGroupIso K _ (baseChanged k K G) (baseChanged ℓ K (baseChanged k ℓ G))
          (GaloisPinningData.baseChangeIsAffineHom K (G := G)) (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G)) P.pinning f) b
        (@SplitPinning.NormalizedRootParametrization.mapGroupIso K _ (baseChanged k K G)
          (baseChanged ℓ K (baseChanged k ℓ G)) (GaloisPinningData.baseChangeIsAffineHom K (G := G))
          (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G)) P.pinning f b (P.rootMaps b))).trans
    (@SplitPinning.NormalizedRootParametrization.mapGroupIso_unitPoint K _ (baseChanged k K G)
      (baseChanged ℓ K (baseChanged k ℓ G)) (GaloisPinningData.baseChangeIsAffineHom K (G := G))
      (GaloisPinningData.baseChangeIsAffineHom K (G := baseChanged k ℓ G)) P.pinning f b (P.rootMaps b))
  have hg : @SplitPinning.NormalizedRootParametrization.unitPoint K _ (baseChanged k K G)
      (GaloisPinningData.baseChangeIsAffineHom K (G := G)) P.pinning b (P.rootMaps b) = (P.rootMaps b).unitPoint := rfl
  exact (congrArg₂ (fun χ v =>
      ((D).apartmentTransportEquiv e f hsq (normalizedSplitChevalleyOrigin hv hH P)).val χ v)
    hχ hu).trans (((D).apartmentTransportEquiv_value e f hsq
      (normalizedSplitChevalleyOrigin hv hH P) _ _).trans
      ((congrArg (fun v => (normalizedSplitChevalleyOrigin hv hH P).val
        (characterLattice.congr P.torusIso (P.pinning.rootDatum.root b.1)) v) hg).trans
        (normalizedSplitChevalleyOrigin_unitPoint hv hH P b)))

include ha hCa in
/-- The image in the transported apartment of the split unadjusted point over `k` is the
chart image of the Chevalley point of the restricted pinning. -/
private theorem transportedOrigin_eq
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left] :
    (D).apartmentTransportEquiv e f hsq (normalizedSplitChevalleyOrigin hv hH P) =
      βm (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ) := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))
  have hincl : (Pℓ).pinning.inclusion = CommGroupScheme.groupHom (Pℓ).torusIso.hom ≫
      (GroupScheme.baseChange (algebraBaseMap ℓ K)).map
        ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) :=
    (Pℓ).inclusion_eq
  have hs : ∀ ψ ∈ relativeRoots (T := (CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
        ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus))
        (G := baseChanged ℓ K (baseChanged k ℓ G))
        ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)),
      ψ ∈ Submodule.span ℤ (Set.range fun b : (Pℓ).pinning.base.support =>
        characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b)) :=
    fun ψ hψ => SplitPinning.mem_span_simpleRoots_of_torusIso (Pℓ).pinning
      (Pℓ).torusIso hincl ψ hψ
  apply KPApartmentData.eq_of_value_eq_of_span ((D).transport e f hsq) _ _ _ hs
  rintro _ ⟨b, rfl⟩
  have hy : (βm (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val
      (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
      ((Pℓ).rootMaps b).unitPoint = 0 := by
    have h1 := congrArg (fun r => rootFunctionValue (baseChanged ℓ K (baseChanged k ℓ G)) r
      (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
      ((Pℓ).rootMaps b).unitPoint) hspec.2.2.2.1
    have h2 : rootFunctionValue (baseChanged ℓ K (baseChanged k ℓ G))
        (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val
        (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
        ((Pℓ).rootMaps b).unitPoint =
      rootFunctionValue ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj (baseChanged k ℓ G))
        (normalizedSplitChevalleyOrigin hvℓ hHℓ (Pℓ)).val
        (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
        ((Pℓ).rootMaps b).unitPoint := rfl
    exact h1.trans (h2.trans (normalizedSplitChevalleyOrigin_unitPoint hvℓ hHℓ (Pℓ) b))
  refine ⟨((Pℓ).rootMaps b).unitPoint, ?_, ?_⟩
  · exact (transportedOrigin_unitPoint hv hH P b).trans hy.symm
  · rw [hy]
    exact WithTop.zero_ne_top

/-- **Chevalley points under finite separable scalar extension.** The extension sends the
unadjusted Chevalley point of the pinning `P` over `k` to the unadjusted Chevalley point of
its restriction `P.baseChangeTower ℓ` over `ℓ`. -/
theorem quasiSplitFiniteSeparableExtension_chevalleyPoint :
    (θ).embedding (B.apartmentMap (B.chevalleyPoint hv hH P hj hjc)) =
      C.apartmentMap (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ) := by
  have := towerIteratedMono (ℓ := ℓ) P hjc
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))
  have hsrc : Hm ((θ).embedding (B.apartmentMap (B.chevalleyPoint hv hH P hj hjc))) =
      ((D).transport e f hsq).apartmentMap
        ((D).apartmentTransportEquiv e f hsq (normalizedSplitChevalleyOrigin hv hH P)) := by
    rw [iteratedSplitMap_comp, B.pinnedGaloisBuildingExtension_origin hv hH P hj hjc,
      KPApartmentData.reducedBuildingTransportEquiv_apartmentMap]
  exact (Hm).injective (hsrc.trans ((congrArg ((D).transport e f hsq).apartmentMap
    (transportedOrigin_eq hv hH P B hj hjc C a ha hCa)).trans
      (hspec.2.1 (C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).symm))

omit [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
include hjc in
/-- The factor of `C.i` through the inclusion of the restricted pinning extends the base
change of the factor of `B.i` through the inclusion of `P`. -/
private theorem splitPartFactor_comp
    (s0 : (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj B.S ⟶ C.S)
    (hs0 : CommGroupScheme.groupHom s0 ≫ C.i =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map B.i) :
    s0 ≫ (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus) =
      (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).map
        (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) := by
  let : IsClosedImmersion (Pℓ).inclusion.hom.hom.left := hjcℓ
  have he : (CommGroupScheme.groupHom s0 ≫ torusCentralizerFactor C.i hjℓ) ≫ (Pℓ).inclusion =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map (torusCentralizerFactor B.i hj) ≫
        (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion := by
    rw [Category.assoc, torusCentralizerFactor_comp, hs0, ← Functor.map_comp,
      torusCentralizerFactor_comp]
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_mono (Pℓ).inclusion.hom.hom.left).mp
  exact congrArg (fun q => q.hom.hom.left) he

include hjc in
/-- The derivative of the comparison: the tower transport of the derivative over `k` is the
derivative over `ℓ` applied to the natural cocharacter map, with the ramification indices
multiplying along the tower. -/
private theorem towerDirection_eq
    (s0 : (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj B.S ⟶ C.S)
    (hs0 : CommGroupScheme.groupHom s0 ≫ C.i =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map B.i) (w : V B.S) :
    cocharacterRealCongr e ((henselianRamificationIndex hv hH K : ℝ) •
        scalarExtensionDirection K
          (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w) =
      (henselianRamificationIndex hvℓ hHℓ K : ℝ) •
        scalarExtensionDirection K
          (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus)
          ((henselianRamificationIndex hv hH ℓ : ℝ) •
            cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)) := by
  have hfac := splitPartFactor_comp hv hH P B hj hjc C a ha hCa s0 hs0
  have hlin : ∀ w : V B.S, cocharacterRealCongr e (scalarExtensionDirection K
        (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w) =
      scalarExtensionDirection K
        (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus)
        (cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul r ν =>
      simp only [scalarExtensionDirection, LinearMap.comp_apply, cocharacterMapReal_tmul,
        LinearMap.baseChange_tmul, cocharacterRealCongr_tmul]
      change r ⊗ₜ[ℤ] (cocharacterLattice.baseChange (algebraBaseMap k K) P.torus
          (ν ≫ (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus)) ≫
            (torusTowerIso k ℓ K P.torus).hom) =
        r ⊗ₜ[ℤ] cocharacterLattice.baseChange (algebraBaseMap ℓ K)
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)
          ((cocharacterLattice.baseChange (algebraBaseMap k ℓ) B.S ν ≫ s0) ≫
            (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus))
      rw [Category.assoc, hfac, ← cocharacterLattice.baseChange_comp,
        cocharacterLattice.baseChange_comp_torusTowerIso]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [map_smul, hlin]
  show ((henselianRamificationIndex hv hH K : ℝ) • scalarExtensionDirection K
        (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus)
        (cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)) :
      V ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj (Pℓ).torus)) =
    (henselianRamificationIndex hvℓ hHℓ K : ℝ) • scalarExtensionDirection K
        (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus)
        ((henselianRamificationIndex hv hH ℓ : ℝ) •
          cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w))
  rw [map_smul, smul_smul, ← Nat.cast_mul, ← henselianRamificationIndex_tower hv hH ℓ K]

/-- **Linear part of the scalar extension on apartments.** On the apartment of `B`, written
around the Chevalley point of `P`, the extension is the affine map to the apartment of `C`,
around the Chevalley point of the restricted pinning, whose derivative is the ramification
index of `ℓ/k` times the natural cocharacter map `V(S) → V(S_ℓ) → V(S')` of the maximal split
torus `S` of `B` into the maximal split torus `S'` of `C`. -/
theorem quasiSplitFiniteSeparableExtension_apartmentMap_vadd
    (s0 : (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj B.S ⟶ C.S)
    (hs0 : CommGroupScheme.groupHom s0 ≫ C.i =
      (GroupScheme.baseChange (algebraBaseMap k ℓ)).map B.i) (w : V B.S) :
    (θ).embedding (B.apartmentMap
        ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc)) =
      C.apartmentMap ((rootAnnihilator C.i).mkQ ((henselianRamificationIndex hv hH ℓ : ℝ) •
          cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)) +ᵥ
        C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ) := by
  have := towerIteratedMono (ℓ := ℓ) P hjc
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_iteratedSplitMap hv hH P B hj hjc C a ha hCa))
  have hp : B.pinnedApartmentExtension hv hH P hj hjc
      ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc) =
      (rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion)).mkQ
          ((henselianRamificationIndex hv hH K : ℝ) • scalarExtensionDirection K
            (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w) +ᵥ
        normalizedSplitChevalleyOrigin hv hH P := by
    rw [B.pinnedApartmentExtension_mk_vadd hv hH P hj hjc,
      B.pinnedApartmentExtension_chevalleyPoint hv hH P hj hjc]
  have hsrc : Hm ((θ).embedding (B.apartmentMap
        ((rootAnnihilator B.i).mkQ w +ᵥ B.chevalleyPoint hv hH P hj hjc))) =
      ((D).transport e f hsq).apartmentMap ((D).apartmentTransportEquiv e f hsq
        ((rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion)).mkQ
          ((henselianRamificationIndex hv hH K : ℝ) • scalarExtensionDirection K
            (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w) +ᵥ
          normalizedSplitChevalleyOrigin hv hH P)) := by
    rw [iteratedSplitMap_comp, B.pinnedGaloisBuildingExtension_apartment hv hH P hj hjc,
      KPApartmentData.reducedBuildingTransportEquiv_apartmentMap, hp]
  have hincl : (Pℓ).pinning.inclusion = CommGroupScheme.groupHom (Pℓ).torusIso.hom ≫
      (GroupScheme.baseChange (algebraBaseMap ℓ K)).map
        ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) :=
    (Pℓ).inclusion_eq
  have hs : ∀ ψ ∈ relativeRoots (T := (CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
        ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus))
        (G := baseChanged ℓ K (baseChanged k ℓ G))
        ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)),
      ψ ∈ Submodule.span ℤ (Set.range fun b : (Pℓ).pinning.base.support =>
        characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b)) :=
    fun ψ hψ => SplitPinning.mem_span_simpleRoots_of_torusIso (Pℓ).pinning
      (Pℓ).torusIso hincl ψ hψ
  have hvec := towerDirection_eq hv hH P B hj hjc C a ha hCa s0 hs0 w
  have hpt : (D).apartmentTransportEquiv e f hsq
        ((rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion)).mkQ
          ((henselianRamificationIndex hv hH K : ℝ) • scalarExtensionDirection K
            (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w) +ᵥ
          normalizedSplitChevalleyOrigin hv hH P) =
      βm ((rootAnnihilator C.i).mkQ ((henselianRamificationIndex hv hH ℓ : ℝ) •
          cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)) +ᵥ
        C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ) := by
    apply KPApartmentData.eq_of_value_eq_of_span ((D).transport e f hsq) _ _ _ hs
    rintro _ ⟨b, rfl⟩
    have hx : ((D).apartmentTransportEquiv e f hsq
          ((rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion)).mkQ
            ((henselianRamificationIndex hv hH K : ℝ) • scalarExtensionDirection K
              (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w) +ᵥ
            normalizedSplitChevalleyOrigin hv hH P)).val
          (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
          ((Pℓ).rootMaps b).unitPoint =
        0 + ((RealTorusSpace.eval ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
            ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus))
          (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
          (cocharacterRealCongr e ((henselianRamificationIndex hv hH K : ℝ) •
            scalarExtensionDirection K
              (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) w)) : ℝ) :
            WithTop ℝ) := by
      rw [KPApartmentData.apartmentTransportEquiv_vadd, Submodule.mkQ_apply,
        translationSpaceTransportEquiv_mk, KPApartmentData.val_mk_vadd_apply,
        transportedOrigin_unitPoint hv hH P b]
    have hy : (βm ((rootAnnihilator C.i).mkQ ((henselianRamificationIndex hv hH ℓ : ℝ) •
            cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)) +ᵥ
          C.chevalleyPoint hvℓ hHℓ (Pℓ) hjℓ hjcℓ)).val
          (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
          ((Pℓ).rootMaps b).unitPoint =
        0 + ((RealTorusSpace.eval ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj (Pℓ).torus)
          (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
          ((henselianRamificationIndex hvℓ hHℓ K : ℝ) • scalarExtensionDirection K
            (Additive.ofMul (torusCentralizerFactor C.i hjℓ) : C.S ⟶ (Pℓ).torus)
            ((henselianRamificationIndex hv hH ℓ : ℝ) •
              cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w))) : ℝ) :
            WithTop ℝ) := by
      have h1 := congrArg (fun r => rootFunctionValue (baseChanged ℓ K (baseChanged k ℓ G)) r
        (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b))
        ((Pℓ).rootMaps b).unitPoint)
        (hspec.2.2.2.2 ((henselianRamificationIndex hv hH ℓ : ℝ) •
          cocharacterMapReal s0 (splitCocharacterBaseChange (K := ℓ) B.S hSB w)))
      refine h1.trans ?_
      change rootFunctionValue ((GroupScheme.baseChange (algebraBaseMap ℓ K)).obj
          (baseChanged k ℓ G)) _ _ _ = _
      unfold rootFunctionValue
      rw [RootFunctionFamily.vadd_apply, normalizedSplitChevalleyOrigin_unitPoint hvℓ hHℓ (Pℓ) b]
    refine ⟨((Pℓ).rootMaps b).unitPoint, hx.trans (hy.trans ?_).symm, ?_⟩
    · exact congrArg (fun z => (0 : WithTop ℝ) + ((RealTorusSpace.eval ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
            ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus))
        (characterLattice.congr (Pℓ).torusIso ((Pℓ).pinning.rootDatum.root b)) z : ℝ) :
          WithTop ℝ)) hvec.symm
    · rw [hy]
      exact WithTop.add_ne_top.2 ⟨WithTop.zero_ne_top, WithTop.coe_ne_top⟩
  exact (Hm).injective (hsrc.trans ((congrArg ((D).transport e f hsq).apartmentMap hpt).trans
    (hspec.2.1 _).symm))

end FiniteSeparable

end Langlands.Geometry.Building
