import Langlands.GroupScheme.IntegralModel.TorusCocharacterStatement
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Cocharacters of integral models of tori: proof -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

section Split

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {H : GroupScheme (Spec (CommRingCat.of K))}

/-- Every cocharacter of the generic fibre of an integral model whose group is a
split torus extends to a cocharacter of the model. -/
theorem exists_baseChangeCocharacter_of_isSplitTorus (N : IntegralModel R K H)
    (hN : IsSplitTorus N.group) (ψ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ H) :
    ∃ χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ N.group,
      Dynamic.baseChangeCocharacter (Spec.algebraMap R K) χ ≫ N.genericIso.hom = ψ := by
  obtain ⟨I, hI, ⟨e⟩⟩ := hN
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of R)) I
  have hS : IsSplitTorus S.toGrp := ⟨I, hI, ⟨Iso.refl _⟩⟩
  obtain ⟨ν, hν, -⟩ := hS.existsUnique_baseChangeCocharacter (Spec.algebraMap R K) S
    (ψ ≫ N.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map e.hom)
  refine ⟨CommGroupScheme.groupHom ν ≫ e.inv, ?_⟩
  have h1 : Dynamic.baseChangeCocharacter (Spec.algebraMap R K)
      (CommGroupScheme.groupHom ν ≫ e.inv) =
      Dynamic.baseChangeCocharacter (Spec.algebraMap R K) (CommGroupScheme.groupHom ν) ≫
        (GroupScheme.baseChange (Spec.algebraMap R K)).map e.inv := by
    simp only [Dynamic.baseChangeCocharacter, Functor.map_comp, Category.assoc]
  rw [h1, hν]
  simp only [Category.assoc, ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, Iso.inv_hom_id, Category.comp_id]

/-- A homomorphism of generic groups from a model whose group is isomorphic to the
multiplicative group into a model whose group is a split torus extends to the models. -/
theorem nonempty_hom_of_isSplitTorus {G : GroupScheme (Spec (CommRingCat.of K))}
    (P : IntegralModel R K G) (ε : P.group ≅ (Gm (Spec (CommRingCat.of R))).toGrp)
    (N : IntegralModel R K H) (hN : IsSplitTorus N.group) (f : G ⟶ H) :
    Nonempty (P.Hom N f) := by
  obtain ⟨χ, hχ⟩ := exists_baseChangeCocharacter_of_isSplitTorus N hN
    ((Gm.baseChangeIso (Spec.algebraMap R K)).inv ≫
      (GroupScheme.baseChange (Spec.algebraMap R K)).map ε.inv ≫ P.genericIso.hom ≫ f)
  refine ⟨⟨ε.hom ≫ χ, ?_⟩⟩
  have hχ' : (GroupScheme.baseChange (Spec.algebraMap R K)).map χ ≫ N.genericIso.hom =
      (GroupScheme.baseChange (Spec.algebraMap R K)).map ε.inv ≫ P.genericIso.hom ≫ f := by
    have h := congrArg (fun k => (Gm.baseChangeIso (Spec.algebraMap R K)).hom ≫ k) hχ
    simpa only [Dynamic.baseChangeCocharacter, Category.assoc, Iso.hom_inv_id_assoc] using h
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hχ', ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, ε.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Split

open Langlands.LocalGalois.Separable GaloisPointComparison

/-- Every cocharacter of the generic fibre of an integral model over `𝒪[F]` whose
group is a relative torus extends to a cocharacter of the model. Over the integers
of the maximal unramified extension the model becomes a split torus, where the
extension is formal; the published unramified extension of homomorphisms from the
smooth model of the multiplicative group then descends it to `𝒪[F]`. -/
theorem torusModelCocharacter : TorusModelCocharacterStatement.{u} := by
  intro F _ _ _ _ T M hM ψ
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  let := (residueToFixedField F).toAlgebra
  let : IsAlgClosure 𝓀[F] (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    fixedFieldResidueIsAlgClosure F
  let : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
    IsAlgClosure.isAlgClosed 𝓀[F]
  let Mgm := multiplicative ↥𝒪[F] F
  have hsplit : IsSplitTorus M.baseChangeUnramified.group :=
    (hM.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))).isSplitTorus_of_henselian
      (k := IsLocalRing.ResidueField (fixedFieldIntegers F)) IsLocalRing.residue_surjective
  obtain ⟨Φ⟩ := nonempty_hom_of_isSplitTorus Mgm.baseChangeUnramified
    (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F)))
    M.baseChangeUnramified hsplit
    ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map ψ)
  obtain ⟨φ⟩ := unramifiedSmoothHomExtension F _ T ψ Mgm M (multiplicative_isSmooth _ _)
    (fun g hg => Φ.map_mem_integralPoints hg)
  let χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group := φ.hom
  have h : (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map χ ≫ M.genericIso.hom =
      (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] F)).hom ≫ ψ := φ.generic_comm
  refine ⟨χ, ?_⟩
  change (Gm.baseChangeIso (Spec.algebraMap ↥𝒪[F] F)).inv ≫
    (GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map χ ≫ M.genericIso.hom = ψ
  rw [h]
  exact Iso.inv_hom_id_assoc _ _

end Langlands.GroupScheme.IntegralModel
