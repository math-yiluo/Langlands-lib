import Langlands.Geometry.Building.ScalarExtensionIndependence.SplittingFieldChange
import Langlands.GroupScheme.Torus.WeylPointTransport
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.Geometry.Building.IntegerValuationBuildingComparison

/-! # Changing the torus of the quasi-split scalar extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

section General

/-- The isomorphism of two commutative group schemes whose homomorphisms to `G` represent the
same subgroup functor, compatible with these homomorphisms. -/
def representedTorusIso {S : Scheme.{u}} {G : GroupScheme S} {F : SubgroupFunctor G}
    {T₁ T₂ : CommGroupScheme S} {t₁ : T₁.toGrp ⟶ G} {t₂ : T₂.toGrp ⟶ G}
    (h₁ : F.IsRepresentedBy t₁) (h₂ : F.IsRepresentedBy t₂) : T₁ ≅ T₂ :=
  CommGroupScheme.isoOfGroupIso (h₁.isoOfIsRepresentedBy h₂)

/-- The isomorphism `representedTorusIso` is compatible with the two homomorphisms to `G`. -/
theorem representedTorusIso_comp {S : Scheme.{u}} {G : GroupScheme S} {F : SubgroupFunctor G}
    {T₁ T₂ : CommGroupScheme S} {t₁ : T₁.toGrp ⟶ G} {t₂ : T₂.toGrp ⟶ G}
    (h₁ : F.IsRepresentedBy t₁) (h₂ : F.IsRepresentedBy t₂) :
    CommGroupScheme.groupHom (representedTorusIso h₁ h₂).hom ≫ t₂ = t₁ :=
  h₁.isoOfIsRepresentedBy_hom_comp h₂

/-- The isomorphism of underlying group schemes of an isomorphism of commutative group
schemes. -/
def commGroupSchemeGroupIso {S : Scheme.{u}} {T T' : CommGroupScheme S} (e : T ≅ T') :
    T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- The identity of a group scheme acts trivially on rational points. -/
theorem rationalPoints_map_id (H : GroupScheme (Spec (CommRingCat.of k)))
    (g : rationalPoints H) : rationalPoints.map (𝟙 H) g = g := by
  rw [rationalPoints.map_apply, Grp.id_hom_hom]
  exact Category.comp_id g

/-- The base change of a factorization `t₁ = φ ≫ t₂`. -/
theorem baseChange_groupHom_comp {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} {t₁ : T₁.toGrp ⟶ G} {t₂ : T₂.toGrp ⟶ G}
    (φ : T₁ ⟶ T₂) (hφ : CommGroupScheme.groupHom φ ≫ t₂ = t₁) :
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap k K)).map φ) ≫
        (GroupScheme.baseChange (algebraBaseMap k K)).map t₂ =
      (GroupScheme.baseChange (algebraBaseMap k K)).map t₁ := by
  rw [← hφ, Functor.map_comp]
  rfl

/-- The base change of a factorization `t₁ = φ ≫ t₂`, as a transport square with the identity
of `G_K`. -/
theorem baseChange_transport_square {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} {t₁ : T₁.toGrp ⟶ G} {t₂ : T₂.toGrp ⟶ G}
    (φ : T₁ ≅ T₂) (hφ : CommGroupScheme.groupHom φ.hom ≫ t₂ = t₁) :
    (GroupScheme.baseChange (algebraBaseMap k K)).map t₁ ≫ (Iso.refl (baseChanged k K G)).hom =
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso φ).hom ≫
        (GroupScheme.baseChange (algebraBaseMap k K)).map t₂ := by
  rw [Iso.refl_hom, Category.comp_id]
  exact (baseChange_groupHom_comp K φ.hom hφ).symm

/-- Transport along the base change of an isomorphism of tori commutes with the Galois
actions. -/
theorem RootFunctionFamily.galoisAction_transportEquiv_baseChange
    {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of k))} (G : GroupScheme (Spec (CommRingCat.of k)))
    (φ : T₁ ≅ T₂) (σ : K ≃ₐ[k] K)
    (ψ : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T₁)
      (baseChanged k K G)) :
    RootFunctionFamily.galoisAction k K T₂ G σ
        (RootFunctionFamily.transportEquiv ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso φ)
          (Iso.refl (baseChanged k K G)) ψ) =
      RootFunctionFamily.transportEquiv ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso φ)
        (Iso.refl (baseChanged k K G)) (RootFunctionFamily.galoisAction k K T₁ G σ ψ) := by
  apply RootFunctionFamily.ext
  intro a g
  rw [RootFunctionFamily.galoisAction_apply, RootFunctionFamily.transportEquiv_apply,
    RootFunctionFamily.transportEquiv_apply, RootFunctionFamily.galoisAction_apply,
    characterLattice.congr_symm_apply, characterLattice.congr_symm_apply, Functor.mapIso_hom,
    characterLattice.galoisRepresentation_naturality, Iso.refl_inv,
    rationalPoints_map_id, rationalPoints_map_id]

/-- The base change of an isomorphism of tori on scaled scalar extension directions. -/
theorem cocharacterRealCongr_baseChange_scalarExtensionDirection
    {S T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of k))} (φ : T₁ ≅ T₂) (s : S ⟶ T₁) (c : ℝ)
    (w : V S) :
    cocharacterRealCongr ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso φ)
        (c • scalarExtensionDirection K s w) = c • scalarExtensionDirection K (s ≫ φ.hom) w := by
  rw [map_smul]
  congr 1
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [scalarExtensionDirection_tmul, cocharacterRealCongr_tmul, Functor.mapIso_hom,
      cocharacterLattice.baseChange_comp, Functor.map_comp, Category.assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Scalar extension directions after a change of the source torus. -/
theorem scalarExtensionDirection_cocharacterRealCongr
    {S S' T : CommGroupScheme (Spec (CommRingCat.of k))} (e : S ≅ S') (s : S' ⟶ T) (w : V S) :
    scalarExtensionDirection K s (cocharacterRealCongr e w) =
      scalarExtensionDirection K (e.hom ≫ s) w := by
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [cocharacterRealCongr_tmul, scalarExtensionDirection_tmul, Category.assoc,
      cocharacterLattice.baseChange_comp, Functor.map_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

end General

section TowerDirection

variable (k ℓ K : Type u) [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]

/-- The base change to `K` of an isomorphism `φ : T₁ ≅ T₂` of tori over `k`, carried to the
iterated base changes through `ℓ`, on scaled scalar extension directions from `ℓ` to `K`. -/
theorem torusTowerIso_baseChange_scalarExtensionDirection
    {T₁ T₂ : CommGroupScheme (Spec (CommRingCat.of k))} (φ : T₁ ≅ T₂)
    {S : CommGroupScheme (Spec (CommRingCat.of ℓ))}
    (s : S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T₁) (c : ℝ) (w : V S) :
    cocharacterRealCongr (torusTowerIso k ℓ K T₂)
        (cocharacterRealCongr ((CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso φ)
          ((cocharacterRealCongr (torusTowerIso k ℓ K T₁)).symm
            (c • scalarExtensionDirection K s w))) =
      c • scalarExtensionDirection K
        (s ≫ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).map φ.hom) w := by
  rw [map_smul, map_smul, map_smul]
  congr 1
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    simp only [scalarExtensionDirection_tmul, cocharacterRealCongr_symm_tmul,
      cocharacterRealCongr_tmul, Functor.mapIso_hom, Category.assoc]
    rw [torusTowerIso_hom_naturality, Iso.inv_hom_id_assoc]
    simp only [cocharacterLattice.baseChange_comp, Functor.map_comp, Category.assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A family over `(G_ℓ)_K` fixed by `σ ∈ Aut_ℓ(K)` comes, through the tower transport, from a
family over `G_K` fixed by `σ` regarded over `k`. -/
theorem RootFunctionFamily.galoisAction_transportEquiv_symm_fixed
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (G : GroupScheme (Spec (CommRingCat.of k)))
    (σ : K ≃ₐ[ℓ] K)
    (ψ : RootFunctionFamily ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)) (baseChanged ℓ K (baseChanged k ℓ G)))
    (hψ : RootFunctionFamily.galoisAction ℓ K ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
      (baseChanged k ℓ G) σ ψ = ψ) :
    RootFunctionFamily.galoisAction k K T G (σ.restrictScalars k)
        ((RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
          (towerBaseChangeIso k ℓ K G).symm).symm ψ) =
      (RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
        (towerBaseChangeIso k ℓ K G).symm).symm ψ := by
  rw [← RootFunctionFamily.galoisAction_tower_fixed_iff, Equiv.apply_symm_apply]
  exact hψ

end TowerDirection

namespace KPApartmentData

variable {k : Type u} [Field k]
  {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : S.toGrp ⟶ G} {j : S'.toGrp ⟶ H} [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  {ω : kˣ → ℝ} (e : S ≅ S') (f : G ≅ H)
  (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ j)
  (D : KPApartmentData i ω) (E : KPApartmentData j ω) (x₀ : D.Apartment)
  (h₀ : RootFunctionFamily.transportEquiv e f x₀.val ∈ E.carrier)

/-- The apartment comparison to separately supplied data on translates by real cocharacter
representatives. -/
theorem apartmentTransportAffineEquivOfMem_mk_vadd (v : V S) (x : D.Apartment) :
    D.apartmentTransportAffineEquivOfMem e f h E x₀ h₀ ((rootAnnihilator i).mkQ v +ᵥ x) =
      (rootAnnihilator j).mkQ (cocharacterRealCongr e v) +ᵥ
        D.apartmentTransportAffineEquivOfMem e f h E x₀ h₀ x := by
  rw [AffineEquiv.map_vadd, apartmentTransportAffineEquivOfMem_linear, Submodule.mkQ_apply,
    Submodule.mkQ_apply, translationSpaceTransportEquiv_mk]

end KPApartmentData

namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : IntegerValuationBuildingData v G) (B' : IntegerValuationBuildingData v H)
  (e : B.S ≅ B'.S) (f : G ≅ H) (h : B.i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)

/-- The apartment comparison of building data on translates by real cocharacter
representatives. -/
theorem apartmentComparison_mk_vadd (x : B.Apartment) (w : V B.S) :
    B.apartmentComparison B' e f h ((rootAnnihilator B.i).mkQ w +ᵥ x) =
      (rootAnnihilator B'.i).mkQ (cocharacterRealCongr e w) +ᵥ B.apartmentComparison B' e f h x :=
  KPApartmentData.apartmentTransportAffineEquivOfMem_mk_vadd e f h B.apartment B'.apartment _ _ w x

end IntegerValuationBuildingData

section PinnedTorusChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  (Q₁ : GaloisCompatiblePinningData k K G) (hj₁ : (torusCentralizer B.i).IsRepresentedBy Q₁.inclusion)
  (hjc₁ : IsClosedSubgroup Q₁.inclusion)
  (Q₂ : GaloisCompatiblePinningData k K G) (hj₂ : (torusCentralizer B.i).IsRepresentedBy Q₂.inclusion)
  (hjc₂ : IsClosedSubgroup Q₂.inclusion)

private instance torusChangeMono (Q : GaloisCompatiblePinningData k K G) :
    Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map Q.inclusion).hom.hom.left := by
  let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k K)).map
    Q.inclusion).hom.hom.left := Q.isMaximalTorus_baseChange.2.1
  infer_instance

set_option quotPrecheck false
local notation "φ" => representedTorusIso hj₁ hj₂
local notation "φK" => (CommGroupScheme.baseChange (algebraBaseMap k K)).mapIso (φ)
local notation "sqK" => baseChange_transport_square K (φ) (representedTorusIso_comp hj₁ hj₂)
local notation "E₁" => normalizedSplitChevalleyApartment hv hH Q₁
local notation "E₂" => normalizedSplitChevalleyApartment hv hH Q₂

/-- The normalized split apartment of one pinning, transported along the isomorphism of the
tori of two pinnings representing the centralizer of the maximal split torus, is the normalized
split apartment of the other pinning. -/
theorem normalizedSplitChevalleyApartment_transport_eq :
    (E₁).transport (φK) (Iso.refl (baseChanged k K G)) (sqK) = E₂ := by
  have hadd (x y : Kˣ) :
      IntegerValuation.order (henselianExtensionValuation hv hH K) (x * y) =
        IntegerValuation.order (henselianExtensionValuation hv hH K) x +
          IntegerValuation.order (henselianExtensionValuation hv hH K) y := by
    simp only [IntegerValuation.order, map_mul, toAdd_mul, Int.cast_add]
  exact KPApartmentData.eq_of_isMaximalTorus_of_isSplitTorus Q₂.pinning.isConnectedReductive
    Q₂.isSplitTorus_baseChange Q₂.isMaximalTorus_baseChange hadd _ _

/-- The transport of every point of the normalized split apartment of the first pinning lies in
the normalized split apartment of the second pinning. -/
theorem normalizedSplitChevalleyApartment_transport_mem (x : (E₁).Apartment) :
    RootFunctionFamily.transportEquiv (φK) (Iso.refl (baseChanged k K G)) x.val ∈ (E₂).carrier := by
  rw [← normalizedSplitChevalleyApartment_transport_eq hv hH B Q₁ hj₁ Q₂ hj₂]
  exact ⟨x.val, x.mem, rfl⟩

local notation "κ" => KPApartmentData.reducedBuildingTransportEquivOfMem (φK)
  (Iso.refl (baseChanged k K G)) (sqK) (E₁) (E₂) (normalizedSplitChevalleyOrigin hv hH Q₁)
  (normalizedSplitChevalleyApartment_transport_mem hv hH B Q₁ hj₁ Q₂ hj₂ _)
local notation "αK" => KPApartmentData.apartmentTransportAffineEquivOfMem (φK)
  (Iso.refl (baseChanged k K G)) (sqK) (E₁) (E₂) (normalizedSplitChevalleyOrigin hv hH Q₁)
  (normalizedSplitChevalleyApartment_transport_mem hv hH B Q₁ hj₁ Q₂ hj₂ _)

omit [FiniteDimensional k K] [IsGalois k K] in
include hjc₂ in
/-- The factor of the maximal split torus through the torus of the second pinning is the factor
through the torus of the first pinning followed by the isomorphism of the tori. -/
theorem torusCentralizerFactor_comp_representedTorusIso :
    (Additive.ofMul (torusCentralizerFactor B.i hj₁) : B.S ⟶ Q₁.torus) ≫ (φ).hom =
      (Additive.ofMul (torusCentralizerFactor B.i hj₂) : B.S ⟶ Q₂.torus) := by
  have : Mono Q₂.inclusion.hom.hom.left := by
    let : IsClosedImmersion Q₂.inclusion.hom.hom.left := hjc₂
    infer_instance
  apply congrArg Additive.ofMul
  have key : (torusCentralizerFactor B.i hj₁ ≫ CommGroupScheme.groupHom (φ).hom) ≫ Q₂.inclusion =
      torusCentralizerFactor B.i hj₂ ≫ Q₂.inclusion := by
    rw [Category.assoc, representedTorusIso_comp, torusCentralizerFactor_comp,
      torusCentralizerFactor_comp]
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  exact (cancel_mono Q₂.inclusion.hom.hom.left).mp (congrArg (fun q => q.hom.hom.left) key)

variable [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]

include hjc₁ hjc₂ in
/-- **The pinned extensions for two tori agree.** The transport along the isomorphism of the
tori of two pinnings, both representing the centralizer of the maximal split torus, carries the
pinned Galois extension of the first pinning to that of the second. -/
theorem reducedBuildingTransportEquivOfMem_pinnedGaloisBuildingExtension (x : B.ReducedBuilding) :
    κ (B.pinnedGaloisBuildingExtension hv hH Q₁ hj₁ hjc₁ x) =
      B.pinnedGaloisBuildingExtension hv hH Q₂ hj₂ hjc₂ x := by
  obtain ⟨α₁, hch₁, hv₁, hfix₁⟩ :=
    (B.isGaloisScalarExtension_pinnedGaloisBuildingExtension hv hH Q₁ hj₁ hjc₁).apartment
  have hs := torusCentralizerFactor_comp_representedTorusIso B Q₁ hj₁ Q₂ hj₂ hjc₂
  refine congrFun ((B.existsUnique_pinnedGaloisBuildingExtension hv hH Q₂ hj₂ hjc₂ (E₂)).unique
    (y₁ := fun x => κ (B.pinnedGaloisBuildingExtension hv hH Q₁ hj₁ hjc₁ x)) ⟨?_, ?_⟩
    ⟨(B.pinnedGaloisBuildingExtension hv hH Q₂ hj₂ hjc₂).injective,
      B.isGaloisScalarExtension_pinnedGaloisBuildingExtension hv hH Q₂ hj₂ hjc₂⟩) x
  · exact fun y z hyz => (B.pinnedGaloisBuildingExtension hv hH Q₁ hj₁ hjc₁).injective
      ((κ).injective hyz)
  · refine ⟨torusCentralizerFactor_comp B.i hj₂, fun g y => ?_,
      fun x => αK (α₁ x), fun x => ?_, fun x w => ?_, fun x σ => ?_⟩
    · rw [B.pinnedGaloisBuildingExtension_smul, KPApartmentData.reducedBuildingTransportEquivOfMem_smul,
        Iso.refl_hom, rationalPoints_map_id]
    · dsimp only
      rw [hch₁, KPApartmentData.reducedBuildingTransportEquivOfMem_apartmentMap]
    · dsimp only
      rw [hv₁, KPApartmentData.apartmentTransportAffineEquivOfMem_mk_vadd,
        cocharacterRealCongr_baseChange_scalarExtensionDirection]
      erw [hs]
    · dsimp only
      rw [KPApartmentData.apartmentTransportAffineEquivOfMem_val,
        RootFunctionFamily.galoisAction_transportEquiv_baseChange, hfix₁ x σ]

end PinnedTorusChange

end Langlands.Geometry.Building
