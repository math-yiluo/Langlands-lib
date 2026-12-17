import Langlands.Geometry.Perverse.GenericCut
import Langlands.Geometry.Perverse.OpenClosedCutProof
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! # Noetherian induction for middle truncation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits
open ZeroObject
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {X : Scheme.{u}}

private theorem reducedComplement (U : X.Opens) :
    ∃ (Z : Scheme.{u}) (_ : AlgebraicGeometry.IsReduced Z) (i : Z ⟶ X) (_ : IsClosedImmersion i),
      IsCompl (Set.range U.ι.base) (Set.range i.base) := by
  let I := Scheme.IdealSheafData.vanishingIdeal U.compl
  refine ⟨I.subscheme, inferInstance, I.subschemeι, inferInstance, ?_⟩
  rw [U.range_ι, I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact isCompl_compl

private def closedRange {Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f] :
    TopologicalSpace.Closeds X := ⟨Set.range f, f.isClosedEmbedding.isClosed_range⟩

private theorem closedRange_lt {Y Z : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    (U : Y.Opens) (hu : (U : Set Y).Nonempty) (i : Z ⟶ Y) [IsClosedImmersion i]
    (hc : IsCompl (Set.range U.ι.base) (Set.range i.base)) :
    closedRange (i ≫ f) < closedRange f := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro x ⟨z, rfl⟩
    exact ⟨i z, rfl⟩
  · obtain ⟨y, hy⟩ := hu
    intro h
    obtain ⟨z, hz⟩ := h (show f y ∈ closedRange f from ⟨y, rfl⟩)
    have hzy : i z = y := f.isClosedEmbedding.injective hz
    have hy' : y ∈ Set.range U.ι := U.range_ι.symm ▸ hy
    exact Set.disjoint_left.mp hc.disjoint hy' ⟨z, hzy⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem hasMiddleCut_of_empty [IsEmpty X] (n : ℤ) : HasMiddleCut ℓ X n := by
  intro K
  let B : Db ℓ X := ⟨0, (ProEtale.boundedConstructible _).prop_zero⟩
  refine ⟨K, B, fun x ↦ isEmptyElim x, ?_, 𝟙 K.obj, 0, 0, contractible_distinguished K.obj⟩
  intro A _ f
  apply ObjectProperty.hom_ext
  exact (isZero_zero _).eq_of_tgt f.hom _

private theorem reducedCuts (h : GenericCutStatement.{u}) {F : Type u} [Field F]
    (hF : IsFiniteOrGeometric F) (hne : ringChar F ≠ ℓ)
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (n : ℤ) (W : TopologicalSpace.Closeds X) :
    ∀ (Y : Scheme.{u}) [AlgebraicGeometry.IsReduced Y] (f : Y ⟶ X) [IsClosedImmersion f],
      closedRange f = W → HasMiddleCut ℓ Y n := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  apply wellFounded_lt.induction W
  clear W
  intro W ih Y _ f _ hf
  cases isEmpty_or_nonempty Y with
  | inl he => exact hasMiddleCut_of_empty ℓ n
  | inr hn =>
    intro K
    obtain ⟨U, hu, hcut⟩ := h F hF ℓ hne Y (f ≫ a) K n
    obtain ⟨Z, _, i, _, hc⟩ := reducedComplement U
    have hlt := (closedRange_lt f U hu i hc).trans_eq hf
    exact openClosedCut F ℓ hne Y (f ≫ a) _ Z U.ι i hc K n hcut (ih _ hlt Z (i ≫ f) rfl)

/-- Generic cuts on nonempty reduced schemes imply middle truncation.
A final gluing with the empty open accounts for arbitrary nilpotents. -/
theorem genericReduction : GenericReductionStatement.{u} := by
  intro h F _ hF ℓ _ hne X a _ _ K n
  obtain ⟨Z, _, i, _, hc⟩ := reducedComplement (⊥ : X.Opens)
  have : IsEmpty (↥((⊥ : X.Opens) : Scheme.{u})) := ⟨fun x ↦ x.property⟩
  exact openClosedCut F ℓ hne X a _ Z (⊥ : X.Opens).ι i hc K n
    (hasMiddleCut_of_empty ℓ n _) (reducedCuts ℓ h hF hne a n _ Z i rfl)

end Langlands.Geometry.Perverse
