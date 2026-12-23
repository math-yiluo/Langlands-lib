import Langlands.Endoscopy.Rigid.TateNakayama
import Langlands.GroupScheme.Torus.FixedFieldSplitting
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Absolute.RegularPerturbation

/-! # The field of a level and splitting of tori there -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The fixed field `E` of the open normal subgroup `N = Gal(K/E)` of a level `(E/F, n)`. -/
abbrev Level.field (i : Level F K) : IntermediateField F K :=
  fixedField (i.subgroup : Subgroup (K ≃ₐ[F] K))

variable [IsSepClosure F K]

theorem Level.fixingSubgroup_field (i : Level F K) :
    i.field.fixingSubgroup = (i.subgroup : Subgroup (K ≃ₐ[F] K)) :=
  GaloisCohomology.fixingSubgroup_fixedField_openSubgroup i.subgroup.toOpenSubgroup

instance Level.finiteDimensional_field (i : Level F K) : FiniteDimensional F i.field :=
  GaloisCohomology.finiteDimensional_fixedField_openSubgroup i.subgroup.toOpenSubgroup

instance Level.isGalois_field (i : Level F K) : IsGalois F i.field := by
  rw [← InfiniteGalois.normal_iff_isGalois, Level.fixingSubgroup_field]
  exact i.subgroup.isNormal'

/-- `Γ_{E/F} = Γ ⧸ N ≃ Gal(E/F)` by restriction. -/
def Level.quotEquiv (i : Level F K) : i.Quot ≃* (i.field ≃ₐ[F] i.field) :=
  have : (⟨(i.subgroup : Subgroup (K ≃ₐ[F] K)), i.subgroup.toOpenSubgroup.isClosed⟩ :
      ClosedSubgroup (K ≃ₐ[F] K)).Normal := i.subgroup.isNormal'
  InfiniteGalois.normalAutEquivQuotient
    ⟨(i.subgroup : Subgroup (K ≃ₐ[F] K)), i.subgroup.toOpenSubgroup.isClosed⟩

theorem Level.quotEquiv_mk (i : Level F K) (σ : K ≃ₐ[F] K) :
    i.quotEquiv (σ : i.Quot) = AlgEquiv.restrictNormalHom i.field σ :=
  rfl

end Langlands.Endoscopy.Rigid

namespace Langlands.GroupScheme

open StarActionFiniteStage

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- A torus splits over a finite Galois intermediate field `E` of the separable closure `K` as
soon as every automorphism of `K` fixing `E` acts trivially on the cocharacters of `T_K`. -/
theorem isSplitTorus_of_fixingSubgroup_cocharacters
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E]
    (h : ∀ g ∈ E.fixingSubgroup,
      ∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T),
        cocharacterLattice.galoisRepresentation F K T g ν = ν) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp := by
  classical
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨E₀, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside K T.toGrp hT
  let L : IntermediateField F K := E ⊔ E₀
  have hEL : E ≤ L := le_sup_left
  have hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le (le_sup_right : E₀ ≤ L) hsplit
  have : FiniteDimensional F L := inferInstance
  have : IsGalois F L := inferInstance
  let : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite F E L
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  have hc : algebraBaseMap E L ≫ algebraBaseMap F E = algebraBaseMap F L :=
    Lie.algebraBaseMap_tower (k := F) (K := E) (L := L)
  apply IsSplitTorus.of_galoisFixedCharacters (k := E) (L := L)
  · exact IsSplitTorus.of_iso (groupTowerIsoOf _ _ _ hc T.toGrp).symm hL
  · intro σ χ
    obtain ⟨χ', rfl⟩ := (characterLattice.congr
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc)).surjective χ
    let g : L ≃ₐ[F] L := σ.restrictScalars F
    obtain ⟨g', hg'⟩ := (AlgEquiv.restrictNormalHom_surjective K :
      Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) L)) g
    have hg'r : g'.restrictNormal L = g := hg'
    have hfixE : g' ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have e1 := AlgEquiv.restrictNormal_commutes g' L ⟨x, hEL hx⟩
      rw [hg'r] at e1
      have e2 : g ⟨x, hEL hx⟩ = ⟨x, hEL hx⟩ := σ.commutes ⟨x, hx⟩
      rw [e2] at e1
      exact e1.symm
    have hcoch : ∀ ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T),
        cocharacterLattice.galoisRepresentation F L T g ν = ν := by
      intro ν
      apply (cocharacterLattice.towerExtension_bijective F L K T hL).1
      rw [cocharacterLattice.towerExtension_galois F L K T hL g g' (fun x => by
        rw [← hg'r]
        exact (AlgEquiv.restrictNormal_commutes g' L x).symm)]
      exact h g' hfixE _
    have hfixL : characterLattice.galoisRepresentation F L T g χ' = χ' := by
      apply hL.isPerfPair_latticePairing.bijective_left.1
      apply LinearMap.ext
      intro ν
      have e := latticePairing_galoisRepresentation F L T g χ' ν
      rw [hcoch] at e
      exact e
    have key := characterLattice.galoisRepresentation_scalarExtension hc T σ χ'
    change characterLattice.galoisRepresentation E L _ σ
        ((towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc).inv ≫ χ') =
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc).inv ≫ χ'
    rw [← key]
    exact congrArg _ hfixL

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Rigid

open Langlands.GroupScheme

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- A torus is split over the field of a level whose subgroup fixes `X_*(S)` pointwise. -/
theorem Level.isSplitTorus_field (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (hS : IsTorus S.toGrp) (i : Level F K)
    (h : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F i.field)).obj S).toGrp :=
  GroupScheme.isSplitTorus_of_fixingSubgroup_cocharacters S hS i.field fun g hg ν =>
    h g (i.fixingSubgroup_field ▸ hg) ν

end Langlands.Endoscopy.Rigid
