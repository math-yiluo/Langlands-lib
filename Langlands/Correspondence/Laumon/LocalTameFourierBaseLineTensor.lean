import Langlands.Correspondence.Laumon.ConstantLisseUnramifiedLine
import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity
import Langlands.Correspondence.Laumon.LocalTameFourierLineReduction
import Langlands.Correspondence.Laumon.TensorLineMonodromy

/-!
# Tensoring tame local Fourier inputs by a line from the constants

The local Fourier base-line comparison preserves the tame stalk property. The scalar in
the comparison is an unramified character of the completion, hence trivial on wild inertia.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Henniart.LocalNumerical
open scoped CategoryTheory.Functor CategoryTheory.Obj TensorProduct

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section General

/-- A module isomorphic to a finite module is finite of the same rank. -/
private theorem finite_finrank_of_iso {R : Type*} [Ring R] {M N : ModuleCat.{u + 1} R}
    (e : M ≅ N) [Module.Finite R N] :
    Module.Finite R M ∧ Module.finrank R M = Module.finrank R N :=
  ⟨Module.Finite.equiv e.toLinearEquiv.symm, e.toLinearEquiv.finrank_eq⟩

/-- Let `α : M ⟶ N` and `β : N ⟶ P` be isomorphisms, `α` intertwining `a` with `b`, and `β`
intertwining `b` with `c` up to a scalar `s = 1`. If `c` is the identity, so is `a`. -/
private theorem eq_id_of_twisted_comm {R : Type*} [Ring R] {M N P : ModuleCat.{u + 1} R}
    (α : M ⟶ N) [IsIso α] (β : N ⟶ P) [IsIso β] {a : M ⟶ M} {b : N ⟶ N} {c : P ⟶ P}
    (s : R) (hs : s = 1) (hα : a ≫ α = α ≫ b)
    (hβ : ∀ v : N, β.hom (b.hom v) = s • c.hom (β.hom v)) (hc : c = 𝟙 P) : a = 𝟙 M := by
  have hb : b = 𝟙 N := by
    rw [← cancel_mono β, Category.id_comp]
    ext v
    simpa only [hs, hc, one_smul, ModuleCat.hom_id, LinearMap.id_coe, id_eq,
      ModuleCat.hom_comp, LinearMap.comp_apply] using hβ v
  rw [← cancel_mono α, hα, hb, Category.comp_id, Category.id_comp]

end General

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
attribute [local instance] endConstantsAlgebra isSepClosure_endConstants

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "η" => puncturedEnd k FourierEnd.zero
local notation "K" => endField k
local notation "Ω" => endGenericClosure k
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "Lisse" => LisseSheaf ℓ η
local notation "BaseLisse" => LisseSheaf ℓ (Spec (CommRingCat.of k))
local notation "GComp" => Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)
local notation "Unramified" => ladicUnramifiedCharacters (LaurentSeries k)
  (SeparableClosure (LaurentSeries k)) ℓ

set_option maxHeartbeats 600000 in
private def localFourierInputTensorBaseIso (V : Lisse) (U : BaseLisse) :
    localFourierInput ℓ (fieldLisseTensor ℓ V (U.upperStar ℓ (puncturedEndToBase k .zero))) ≅
      localFourierInput ℓ V ⊗ (L((puncturedEndToBase k .zero)^*⟦Λ⟧)).obj
        (lisseComplex ℓ (Spec (.of k)) U).obj := by
  let f := puncturedEndToBase k .zero
  let W := U.upperStar ℓ f
  let Q := (adicSheafEquivCondensedMod ℓ η).functor
  let D := DerivedCategory.singleFunctor
    (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology η) Ab.{u + 1}) (condensedRingObj Λ η)) 0
  let e₁ := ((ordinaryTensorBifunctorIso ℓ η).app W.obj).app V.obj
  let e₂ := adicSheafEquivCondensedModTensorIso ℓ η V.obj W.obj
  let e₃ := V.property.isLocallyFree.singleFunctorTensorObjIso (Q.obj W.obj) 0
  let e₄ := D.mapIso ((adicUpperStarCompCondensedModIso ℓ f).app U.obj) ≪≫
    (((f)^*⟦Λ⟧).mapDerivedCategorySingleFunctor 0).symm.app _ ≪≫
      (leftDerivedUpperStarIsoMapDerivedCategory Λ f).symm.app _
  exact D.mapIso (Q.mapIso e₁ ≪≫ e₂.symm) ≪≫ e₃.symm ≪≫ (Iso.refl _ ⊗ᵢ e₄)

private theorem endLisseRank_unramifiedTensor (V : Lisse) (χ : Unramified) :
    endLisseRank ℓ (fieldLisseTensor ℓ V ((unramifiedLine k ℓ χ).upperStar ℓ
      (puncturedEndToBase k .zero))) = endLisseRank ℓ V := by
  let U := (unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero)
  have hr : endLisseRank ℓ U = 1 :=
    (rank_endCompletionLisseFunctor_obj k ℓ U).symm.trans
      (completedUnramifiedLine_rank_monodromy k ℓ χ .zero).1
  refine (@fieldMonodromyTensorEquiv ℓ _ _ Ω _ _ _ _ V U).toLinearEquiv.finrank_eq.symm.trans ?_
  change Module.finrank (PadicAlgCl ℓ) ((fieldMonodromyRepresentation ℓ K Ω V) ⊗[PadicAlgCl ℓ]
    (fieldMonodromyRepresentation ℓ K Ω U)) = endLisseRank ℓ V
  rw [Module.finrank_tensorProduct]
  change endLisseRank ℓ V * endLisseRank ℓ U = endLisseRank ℓ V
  rw [hr, mul_one]

private theorem unramifiedCharacter_eq_one_of_mem_wild (χ : Unramified) {σ : GComp}
    (hσ : σ ∈ Ramification.Local.localWildInertia (LaurentSeries k)
      (SeparableClosure (LaurentSeries k))) : χ.1 σ = 1 :=
  χ.2.1 ⟨σ, localWildInertia_le_absoluteInertia _ _ hσ⟩

variable [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

set_option maxHeartbeats 800000 in
private theorem hasTameLocalFourierStalk_unramifiedTensor
    (hTensor : LocalFourierBaseLineTensorStatement.{u}) (S : LocalFourierSystem k)
    (V : Lisse) (χ : Unramified) (hV : HasTameLocalFourierStalk ℓ ψ φ S V) :
    HasTameLocalFourierStalk ℓ ψ φ S
      (fieldLisseTensor ℓ V ((unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero))) := by
  obtain ⟨S₀, _, _, hPhase⟩ := hTensor k ℓ ψ χ
  obtain ⟨κ, hTwist⟩ := hPhase φ
  obtain ⟨t⟩ := hTwist.1
  obtain ⟨hIso, hIntertwine⟩ := hTwist.2 V t
  let C := localFourierInput ℓ V ⊗
    (L((puncturedEndToBase k .zero)^*⟦Λ⟧)).obj (unramifiedLineComplex ℓ χ)
  let g := localFourierInputTensorBaseIso ℓ V (unramifiedLine k ℓ χ)
  have hα : IsIso (localFourierStalkMap ℓ ψ φ S₀ g.hom) :=
    isIso_localFourierStalkMap ℓ ψ φ S₀ g
  let β : localFourierStalk ℓ ψ φ C ⟶ localFourierStalk ℓ ψ φ (localFourierInput ℓ V) :=
    (DerivedCategory.homologyFunctor _ 1).map (pointComplexMap Λ
      (L((rationalStrictChartPoint (localFourierClosedPoint k)
        (localFourierClosedPoint_chart k))^*⟦Λ⟧).map
        (S₀.1.map Λ
          (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
              (κ.app (localFourierInput ℓ V)).hom ≫
            (strictBaseLineTrivialization (localFourierChart k) Λ (unramifiedLineComplex ℓ χ)
              ((localFourierKernel ℓ ψ φ).obj (localFourierInput ℓ V)) t).hom))))
  have hβ : IsIso β := Functor.map_isIso _ _
  have := hV.1
  have hF := finite_finrank_of_iso (asIso (localFourierStalkMap ℓ ψ φ S₀ g.hom) ≪≫ asIso β)
  refine ⟨hF.1, hF.2.trans (hV.2.1.trans
    (congrArg (tameFourierRank φ) (endLisseRank_unramifiedTensor ℓ V χ).symm)), ?_⟩
  intro σ hσ
  have hW := localFourierStalkMap_wild_equivariant ℓ ψ φ S₀ g.hom hσ
  refine (localFourierStalkAction_eq_of_systems ℓ ψ φ S S₀ _ σ).trans ?_
  obtain ⟨τ, hτ, rfl⟩ :=
    Subgroup.mem_map.mp (mem_map_localWildInertia_of_mem_endWildInertia k hσ)
  refine eq_id_of_twisted_comm (localFourierStalkMap ℓ ψ φ S₀ g.hom) β
    (Profinite.PadicAlgCl.constRingHom ℓ (χ.1 τ : PadicAlgCl ℓ)) ?_ hW (hIntertwine 1 τ) ?_
  · rw [unramifiedCharacter_eq_one_of_mem_wild ℓ χ hτ, Units.val_one, map_one]
  · exact (localFourierStalkAction_eq_of_systems ℓ ψ φ S₀ S _ _).trans (hV.2.2 _ hσ)

/-- The unramified line comparison implies that tensoring by any lisse line on the constants
preserves the tame Fourier stalk property. -/
def LocalTameFourierBaseLineTensorReductionStatement : Prop :=
  LocalFourierBaseLineTensorStatement.{u} → TameLocalFourierBaseLineTensorStatement.{u}

set_option maxHeartbeats 600000 in
theorem localTameFourierBaseLineTensor :
    LocalTameFourierBaseLineTensorReductionStatement.{u} := by
  intro h k _ _ ℓ _ _ ψ _ φ S V U hU hV
  obtain ⟨χ, ⟨e⟩⟩ := exists_unramifiedLine_iso_of_constant_rank_one k ℓ U hU
  let f := puncturedEndToBase k .zero
  let W := U.upperStar ℓ f
  let eW := (adicUpperStar ℓ f).mapIso ((ObjectProperty.ι _).mapIso e)
  let eT : fieldLisseTensor ℓ V W ≅ fieldLisseTensor ℓ V ((unramifiedLine k ℓ χ).upperStar ℓ f) :=
    lisseIsoFieldLisseTensor (ℓ := ℓ)
      (((ordinaryTensorBifunctorIso ℓ _).app W.obj).app V.obj ≪≫ (Iso.refl _ ⊗ᵢ eW))
  exact hasTameLocalFourierStalk_of_lisseIso ℓ ψ φ S eT
    (hasTameLocalFourierStalk_unramifiedTensor ℓ ψ φ h S V χ hV)

end Langlands.Henniart.Laumon
