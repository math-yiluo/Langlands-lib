import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Rational.RootFixedTorusSplitting
import Langlands.GroupScheme.Torus.SplitPartGaloisCharacter
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization

/-! # Splitting of a torus over the fixed field of its character action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

open StarActionFiniteStage

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- A torus splits over a finite Galois intermediate field `E` of the separable
closure `Ω` as soon as every automorphism of `Ω` fixing `E` acts
trivially on the characters of `T_Ω`. -/
theorem isSplitTorus_of_fixingSubgroup (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (E : IntermediateField F Ω) [FiniteDimensional F E] [IsGalois F E]
    (h : ∀ g ∈ E.fixingSubgroup,
      ∀ χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T),
        characterLattice.galoisRepresentation F Ω T g χ = χ) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp := by
  classical
  obtain ⟨E₀, hfin, hgal, hsplit⟩ :=
    Geometry.Building.exists_finiteGaloisSplittingField_inside Ω T.toGrp hT
  let L : IntermediateField F Ω := E ⊔ E₀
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
    obtain ⟨g', hg'⟩ := (AlgEquiv.restrictNormalHom_surjective (SeparableClosure F) :
      Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := SeparableClosure F) L)) g
    have hg'r : g'.restrictNormal L = g := hg'
    have hfixE : g' ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have e1 := AlgEquiv.restrictNormal_commutes g' L ⟨x, hEL hx⟩
      rw [hg'r] at e1
      have e2 : g ⟨x, hEL hx⟩ = ⟨x, hEL hx⟩ := σ.commutes ⟨x, hx⟩
      rw [e2] at e1
      exact e1.symm
    have hinj : Function.Injective (fun c : characterLattice
        ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T) =>
        (characterTowerEquiv F L Ω T).symm (characterLattice.baseChange (algebraBaseMap L Ω)
          ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T) c)) :=
      (characterTowerEquiv F L Ω T).symm.injective.comp
        (hL.characterLattice_baseChange_bijective (algebraBaseMap L Ω) _).injective
    have hfixL : characterLattice.galoisRepresentation F L T g χ' = χ' := by
      apply hinj
      have e := characterLattice.towerExtension_restrictNormal (k := F) (K := L) (E := Ω) g' χ'
      rw [hg'r] at e
      simp only
      rw [e, h g' hfixE]
    have key := characterLattice.galoisRepresentation_scalarExtension hc T σ χ'
    change characterLattice.galoisRepresentation E L _ σ
        ((towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc).inv ≫ χ') =
      (towerIsoOf (algebraBaseMap F E) (algebraBaseMap E L) T (algebraBaseMap F L) hc).inv ≫ χ'
    rw [← key]
    exact congrArg _ hfixL

end Langlands.GroupScheme
