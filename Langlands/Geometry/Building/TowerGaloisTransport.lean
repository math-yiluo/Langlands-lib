import Langlands.Geometry.Building.ScalarExtensionTower
import Langlands.Geometry.Building.CrossTorusBuildingComparison
import Langlands.Geometry.Building.TameDescent.TowerAction
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Galois actions on apartments transported along a field tower -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.StarActionFiniteStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.GaloisPointComparison

variable (k ℓ K : Type u) [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  (G : GroupScheme (Spec (CommRingCat.of k)))

/-- On rational points, the tower comparison carries extension from `ℓ` to `K` of a
point of `G ×ₖ ℓ` to its extension along the field embedding. -/
theorem rationalPoints_map_towerBaseChangeIso_rationalExtend
    (g : rationalPoints (baseChanged k ℓ G)) :
    rationalPoints.map (towerBaseChangeIso k ℓ K G).hom
        (rationalExtend ℓ K (baseChanged k ℓ G) g) =
      fieldEmbeddingSectionHom k ℓ K G g := by
  rw [towerBaseChangeIso_map_rationalExtend]
  apply (baseChangeCoeffEquiv k K G).injective
  rw [baseChangeCoeffEquiv_relativeRationalExtend, baseChangeCoeffEquiv_fieldEmbeddingSectionHom]

private theorem groupTowerIsoOf_inv_fst' {S U V : Scheme.{u}} (b' : U ⟶ S) (j' : V ⟶ U)
    (H : GroupScheme S) (c' : V ⟶ S) (hc' : j' ≫ b' = c') :
    (groupTowerIsoOf b' j' c' hc' H).inv.hom.hom.left ≫ pullback.fst H.X.hom c' =
      pullback.fst (pullback.snd H.X.hom b') j' ≫ pullback.fst H.X.hom b' := by
  subst c'
  rw [groupTowerIsoOf, eqToIso_refl, Iso.refl_trans]
  exact baseChangeCompIso_inv_fst b' j' H

private theorem groupTowerIso_inv_fst :
    (groupTowerIso k ℓ K G).inv.hom.hom.left ≫ pullback.fst G.X.hom (baseMap k K) =
      pullback.fst (pullback.snd G.X.hom (baseMap k ℓ)) (baseMap ℓ K) ≫
        pullback.fst G.X.hom (baseMap k ℓ) :=
  groupTowerIsoOf_inv_fst' _ _ G _ _

/-- The two presentations of the comparison between iterated and direct base change
agree. -/
theorem groupTowerIso_inv_eq_towerBaseChangeIso_hom :
    (groupTowerIso k ℓ K G).inv = (towerBaseChangeIso k ℓ K G).hom := by
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (groupTowerIso_inv_fst k ℓ K G).trans (towerBaseChangeIso_hom_fst k ℓ K G).symm
  · exact (Over.w (groupTowerIso k ℓ K G).inv.hom.hom).trans
      (Over.w (towerBaseChangeIso k ℓ K G).hom.hom.hom).symm

/-- The forward group tower isomorphism is the inverse tower comparison. -/
theorem groupTowerIso_hom_eq_towerBaseChangeIso_inv :
    (groupTowerIso k ℓ K G).hom = (towerBaseChangeIso k ℓ K G).inv := by
  calc (groupTowerIso k ℓ K G).hom
      = (groupTowerIso k ℓ K G).hom ≫ (towerBaseChangeIso k ℓ K G).hom ≫
          (towerBaseChangeIso k ℓ K G).inv := by rw [Iso.hom_inv_id, Category.comp_id]
    _ = (towerBaseChangeIso k ℓ K G).inv := by
      rw [← groupTowerIso_inv_eq_towerBaseChangeIso_hom, Iso.hom_inv_id_assoc]

/-- The base changes of `j : T → G` are compatible with the torus tower isomorphism
and the inverse tower comparison. -/
theorem towerBaseChangeIso_square {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G) :
    (GroupScheme.baseChange (algebraBaseMap k K)).map j ≫ (towerBaseChangeIso k ℓ K G).symm.hom =
      CommGroupScheme.groupHom (torusTowerIso k ℓ K T).hom ≫
        (GroupScheme.baseChange (algebraBaseMap ℓ K)).map
          ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map j) := by
  rw [Iso.symm_hom, ← groupTowerIso_hom_eq_towerBaseChangeIso_inv]
  exact torusTowerIso_square k ℓ K T j

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

section Families

variable (k ℓ K : Type u) [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  (T : CommGroupScheme (Spec (CommRingCat.of k)))
  (G : GroupScheme (Spec (CommRingCat.of k)))

local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k ℓ)) T

private theorem restrictScalars_inv (σ : K ≃ₐ[ℓ] K) :
    (σ.restrictScalars k)⁻¹ = σ⁻¹.restrictScalars k :=
  AlgEquiv.ext fun _ => rfl

private theorem congr_symm_galoisRepresentation (σ : K ≃ₐ[ℓ] K)
    (a : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj T_ℓ)) :
    (characterLattice.congr (torusTowerIso k ℓ K T)).symm
        (characterLattice.galoisRepresentation ℓ K T_ℓ σ a) =
      characterLattice.galoisRepresentation k K T (σ.restrictScalars k)
        ((characterLattice.congr (torusTowerIso k ℓ K T)).symm a) := by
  apply (characterLattice.congr (torusTowerIso k ℓ K T)).injective
  rw [AddEquiv.apply_symm_apply]
  have h := characterTowerEquiv_galoisRepresentation k ℓ K T σ
    ((characterLattice.congr (torusTowerIso k ℓ K T)).symm a)
  rw [characterTowerEquiv_apply, characterTowerEquiv_apply,
    characterLattice.congr_symm_apply, Iso.inv_hom_id_assoc] at h
  rw [characterLattice.congr_apply, characterLattice.congr_symm_apply]
  exact h.symm

/-- Pointwise form of the tower compatibility of Galois actions. -/
theorem RootFunctionFamily.transportEquiv_tower_galoisAction_apply (σ : K ≃ₐ[ℓ] K)
    (φ : RootFunctionFamily
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T) (baseChanged k K G))
    (a : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj T_ℓ))
    (g : rationalPoints (baseChanged ℓ K (baseChanged k ℓ G))) :
    RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T) (towerBaseChangeIso k ℓ K G).symm
        (RootFunctionFamily.galoisAction k K T G (σ.restrictScalars k) φ) a g =
      RootFunctionFamily.galoisAction ℓ K T_ℓ (baseChanged k ℓ G) σ
        (RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
          (towerBaseChangeIso k ℓ K G).symm φ) a g := by
  rw [RootFunctionFamily.transportEquiv_apply, RootFunctionFamily.galoisAction_apply,
    RootFunctionFamily.galoisAction_apply, RootFunctionFamily.transportEquiv_apply,
    Iso.symm_inv, restrictScalars_inv, congr_symm_galoisRepresentation k ℓ K T σ⁻¹ a,
    towerBaseChangeIso_map_rationalConjugate k ℓ K G σ⁻¹ g]

/-- Transport along the torus tower isomorphism and the inverse tower comparison
carries the Galois action of `σ ∈ Aut_ℓ(K)`, regarded over `k`, to its Galois action
over `ℓ`. -/
theorem RootFunctionFamily.transportEquiv_tower_galoisAction (σ : K ≃ₐ[ℓ] K)
    (φ : RootFunctionFamily
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T) (baseChanged k K G)) :
    RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T) (towerBaseChangeIso k ℓ K G).symm
        (RootFunctionFamily.galoisAction k K T G (σ.restrictScalars k) φ) =
      RootFunctionFamily.galoisAction ℓ K T_ℓ (baseChanged k ℓ G) σ
        (RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
          (towerBaseChangeIso k ℓ K G).symm φ) := by
  apply RootFunctionFamily.ext
  intro a g
  exact RootFunctionFamily.transportEquiv_tower_galoisAction_apply k ℓ K T G σ φ a g

/-- A family over `G ×ₖ K` is fixed by `σ ∈ Aut_ℓ(K)` through `k` exactly when its
tower transport is fixed by `σ` over `ℓ`. -/
theorem RootFunctionFamily.galoisAction_tower_fixed_iff (σ : K ≃ₐ[ℓ] K)
    (φ : RootFunctionFamily
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T) (baseChanged k K G)) :
    RootFunctionFamily.galoisAction ℓ K T_ℓ (baseChanged k ℓ G) σ
        (RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
          (towerBaseChangeIso k ℓ K G).symm φ) =
        RootFunctionFamily.transportEquiv (torusTowerIso k ℓ K T)
          (towerBaseChangeIso k ℓ K G).symm φ ↔
      RootFunctionFamily.galoisAction k K T G (σ.restrictScalars k) φ = φ := by
  rw [← RootFunctionFamily.transportEquiv_tower_galoisAction]
  exact (RootFunctionFamily.transportEquiv _ _).injective.eq_iff

end Families

private theorem rationalPoints_map_inv_map_hom' {F : Type u} [Field F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (c : G ≅ H) (x : rationalPoints G) :
    rationalPoints.map c.inv (rationalPoints.map c.hom x) = x := by
  change (x ≫ c.hom.hom.hom) ≫ c.inv.hom.hom = x
  simp only [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom,
    Category.comp_id]

section Factor

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ G)

local notation "e" => torusTowerIso k ℓ K T
local notation "f" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "hsq" => towerBaseChangeIso_square k ℓ K j

private instance towerSourceAffine : IsAffineHom (baseChanged k ℓ G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance towerTargetAffine : IsAffineHom (baseChanged k K G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap k K))
  infer_instance
private instance towerIteratedAffine :
    IsAffineHom (baseChanged ℓ K (baseChanged k ℓ G)).X.hom := by
  change IsAffineHom (Limits.pullback.snd (baseChanged k ℓ G).X.hom (baseMap ℓ K))
  infer_instance

variable (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map j).hom.hom.left]
  [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
    ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map j)).hom.hom.left]
  {ω : Kˣ → ℝ}
  (D : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    (G := baseChanged k K G) ((GroupScheme.baseChange (algebraBaseMap k K)).map j) ω)

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] in
private theorem transport_symm_smul (g : rationalPoints (baseChanged ℓ K (baseChanged k ℓ G)))
    (q : (D.transport e f hsq).ReducedBuilding) :
    (D.reducedBuildingTransportEquiv e f hsq).symm (g • q) =
      rationalPoints.map (towerBaseChangeIso k ℓ K G).hom g •
        (D.reducedBuildingTransportEquiv e f hsq).symm q := by
  apply (D.reducedBuildingTransportEquiv e f hsq).injective
  rw [Equiv.apply_symm_apply, KPApartmentData.reducedBuildingTransportEquiv_smul,
    Equiv.apply_symm_apply, Iso.symm_hom, rationalPoints_map_inv_map_hom']

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] in
private theorem transport_symm_apartmentMap (y : (D.transport e f hsq).Apartment) :
    (D.reducedBuildingTransportEquiv e f hsq).symm ((D.transport e f hsq).apartmentMap y) =
      D.apartmentMap ((D.apartmentTransportEquiv e f hsq).symm y) := by
  apply (D.reducedBuildingTransportEquiv e f hsq).injective
  rw [Equiv.apply_symm_apply, KPApartmentData.reducedBuildingTransportEquiv_apartmentMap,
    Equiv.apply_symm_apply]

variable (F : B.ReducedBuilding ↪ D.ReducedBuilding)
  (H : C.ReducedBuilding ↪ (D.transport (torusTowerIso k ℓ K T) (Iso.symm (towerBaseChangeIso k ℓ K G)) (towerBaseChangeIso_square k ℓ K j)).ReducedBuilding)
  (α : B.Apartment → D.Apartment) (β : C.Apartment → (D.transport (torusTowerIso k ℓ K T) (Iso.symm (towerBaseChangeIso k ℓ K G)) (towerBaseChangeIso_square k ℓ K j)).Apartment)
  (hF : ∀ (g : rationalPoints G) (x : B.ReducedBuilding),
    F (g • x) = rationalExtend k K G g • F x)
  (hH' : ∀ (g : rationalPoints (baseChanged k ℓ G)) (x : C.ReducedBuilding),
    H (g • x) = rationalExtend ℓ K (baseChanged k ℓ G) g • H x)
  (hα : ∀ x : B.Apartment, F (B.apartmentMap x) = D.apartmentMap (α x))
  (hβ : ∀ y : C.Apartment, H (C.apartmentMap y) = (D.transport (torusTowerIso k ℓ K T) (Iso.symm (towerBaseChangeIso k ℓ K G)) (towerBaseChangeIso_square k ℓ K j)).apartmentMap (β y))
  (hfix : ∀ (x : B.Apartment) (σ : K ≃ₐ[k] K),
    RootFunctionFamily.galoisAction k K T G σ (α x).val = (α x).val)
  (hβrange : Set.range β = {y | ∀ σ : K ≃ₐ[ℓ] K,
    RootFunctionFamily.galoisAction ℓ K
      ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T) (baseChanged k ℓ G) σ y.val =
        y.val})

/-- The split map over `ℓ` carried back to the direct base change. -/
def towerTransportedEmbedding : C.ReducedBuilding ↪ D.ReducedBuilding :=
  H.trans (D.reducedBuildingTransportEquiv e f hsq).symm.toEmbedding

include hH' in
private theorem towerTransportedEmbedding_smul (g : rationalPoints (baseChanged k ℓ G))
    (x : C.ReducedBuilding) :
    towerTransportedEmbedding hv hH j C D H (g • x) =
      fieldEmbeddingSectionHom k ℓ K G g • towerTransportedEmbedding hv hH j C D H x := by
  change (D.reducedBuildingTransportEquiv e f hsq).symm (H (g • x)) =
    _ • (D.reducedBuildingTransportEquiv e f hsq).symm (H x)
  rw [hH', transport_symm_smul, rationalPoints_map_towerBaseChangeIso_rationalExtend]

include hβ in
private theorem towerTransportedEmbedding_apartmentMap (y : C.Apartment) :
    towerTransportedEmbedding hv hH j C D H (C.apartmentMap y) =
      D.apartmentMap ((D.apartmentTransportEquiv e f hsq).symm (β y)) := by
  change (D.reducedBuildingTransportEquiv e f hsq).symm (H (C.apartmentMap y)) = _
  rw [hβ, transport_symm_apartmentMap]

include hβrange in
private theorem towerTransported_range :
    Set.range ((D.apartmentTransportEquiv e f hsq).symm ∘ β) = {y | ∀ σ : K ≃ₐ[ℓ] K,
      RootFunctionFamily.galoisAction k K T G (σ.restrictScalars k) y.val = y.val} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨z, rfl⟩ σ
    have hz : β z ∈ Set.range β := Set.mem_range_self z
    rw [hβrange] at hz
    rw [← RootFunctionFamily.galoisAction_tower_fixed_iff k ℓ K T G σ,
      KPApartmentData.apartmentTransportEquiv_symm_val, Equiv.apply_symm_apply]
    exact hz σ
  · intro hy
    have hmem : D.apartmentTransportEquiv e f hsq y ∈ Set.range β := by
      rw [hβrange]
      intro σ
      rw [KPApartmentData.apartmentTransportEquiv_val]
      exact (RootFunctionFamily.galoisAction_tower_fixed_iff k ℓ K T G σ y.val).mpr (hy σ)
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, by rw [hz, Equiv.symm_apply_apply]⟩

/-- The scalar extension to `ℓ` obtained from a split map over `k` into the direct
base change and a split map over `ℓ` into the iterated base change. -/
def scalarExtensionThroughIteratedSplitTower : FiniteSeparableBuildingExtension B ℓ :=
  scalarExtensionThroughSplitTower hv hH B j C D F (towerTransportedEmbedding hv hH j C D H)
    α ((D.apartmentTransportEquiv e f hsq).symm ∘ β) hF
    (towerTransportedEmbedding_smul hv hH j C D H hH')
    hα (towerTransportedEmbedding_apartmentMap hv hH j C D H β hβ) hfix
    (towerTransported_range hv hH j C D β hβrange)

/-- The factored embedding followed by the split map over `ℓ` is the split map over
`k`, carried to the iterated base change. -/
theorem scalarExtensionThroughIteratedSplitTower_comp (x : B.ReducedBuilding) :
    H ((scalarExtensionThroughIteratedSplitTower hv hH B j C D F H α β hF hH' hα hβ hfix
      hβrange).embedding x) = D.reducedBuildingTransportEquiv e f hsq (F x) := by
  have h := scalarExtensionThroughSplitTower_comp hv hH B j C D F
    (towerTransportedEmbedding hv hH j C D H) α ((D.apartmentTransportEquiv e f hsq).symm ∘ β) hF
    (towerTransportedEmbedding_smul hv hH j C D H hH')
    hα (towerTransportedEmbedding_apartmentMap hv hH j C D H β hβ) hfix
    (towerTransported_range hv hH j C D β hβrange) x
  apply (D.reducedBuildingTransportEquiv e f hsq).symm.injective
  rw [Equiv.symm_apply_apply, ← h]
  rfl

end Factor

end Langlands.Geometry.Building
