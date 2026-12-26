import Langlands.Representation.Aubert.General.RationalAubertContragredientNaturality
import Langlands.Representation.Aubert.General.RationalAubertEquivalence
import Langlands.Representation.Aubert.General.RationalAubertExactProof
import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction

/-! # Natural involutivity of the connected Aubert functor and the contragredient -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v w₁ w₂

namespace Langlands.SmoothRep

variable {H : Type w₁} [Group H] [TopologicalSpace H]

/-- A natural isomorphism `F ⋙ F ≅ 𝟭` of the restriction of `F` to finite-length
representations is the same as a natural isomorphism `ι ⋙ F ⋙ F ≅ ι`. -/
theorem nonempty_finiteLengthAction_comp_iso_iff
    (F : SmoothRep.{0, w₁, w₂} ℂ H ⥤ SmoothRep.{0, w₁, w₂} ℂ H) (hF : PreservesFiniteLength F) :
    Nonempty (finiteLengthAction F hF ⋙ finiteLengthAction F hF ≅
        𝟭 (finiteLengthProperty.{w₁, w₂} H).FullSubcategory) ↔
      Nonempty ((finiteLengthProperty.{w₁, w₂} H).ι ⋙ F ⋙ F ≅
        (finiteLengthProperty.{w₁, w₂} H).ι) :=
  ⟨fun ⟨d⟩ => ⟨Functor.isoWhiskerRight d (finiteLengthProperty H).ι⟩,
    fun ⟨d⟩ => ⟨((finiteLengthProperty H).fullyFaithfulι.whiskeringRight _).preimageIso d⟩⟩

/-- A natural isomorphism `V ⋙ F ≅ F.op ⋙ V` between the restrictions to finite-length
representations, `V` the smooth contragredient, is the same as a natural isomorphism
`F(X^∨) ≅ (F X)^∨` for finite-length `X`. -/
theorem nonempty_finiteLengthContragredient_comp_iso_iff [IsTopologicalGroup H]
    (hc : Aubert.General.ContragredientPreservesFiniteLength.{w₁, w₂} H)
    (F : SmoothRep.{0, w₁, w₂} ℂ H ⥤ SmoothRep.{0, w₁, w₂} ℂ H) (hF : PreservesFiniteLength F) :
    Nonempty (finiteLengthContragredient hc ⋙ finiteLengthAction F hF ≅
        (finiteLengthAction F hF).op ⋙ finiteLengthContragredient hc) ↔
      Nonempty ((finiteLengthProperty.{w₁, w₂} H).ι.op ⋙ contragredientFunctor ⋙ F ≅
        (finiteLengthProperty.{w₁, w₂} H).ι.op ⋙ F.op ⋙ contragredientFunctor) :=
  ⟨fun ⟨c⟩ => ⟨Functor.isoWhiskerRight c (finiteLengthProperty H).ι⟩,
    fun ⟨c⟩ => ⟨((finiteLengthProperty H).fullyFaithfulι.whiskeringRight _).preimageIso c⟩⟩

end Langlands.SmoothRep

namespace Langlands.Aubert.General

variable {C : Type w₁} [Category.{w₂} C]

/-- For an anti-equivalence `e : C ≌ Cᵒᵖ`, given `D ⋙ e.functor ⊣ D.op ⋙ e.inverse`,
the functor `e.functor ⋙ D.op ⋙ e.inverse` is right adjoint to `D`. -/
def adjunctionOfDualSelfAdjunction (D : C ⥤ C) (e : C ≌ Cᵒᵖ)
    (a : D ⋙ e.functor ⊣ D.op ⋙ e.inverse) :
    D ⊣ e.functor ⋙ D.op ⋙ e.inverse :=
  (a.comp e.symm.toAdjunction).ofNatIsoLeft
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D e.unitIso.symm ≪≫ D.rightUnitor)

/-- For an autoequivalence `D` with `D ⋙ e.functor ⊣ D.op ⋙ e.inverse`, the functor
`e.functor ⋙ D.op ⋙ e.inverse` is naturally isomorphic to `D.inv`. -/
def invIsoOfDualSelfAdjunction (D : C ⥤ C) [D.IsEquivalence] (e : C ≌ Cᵒᵖ)
    (a : D ⋙ e.functor ⊣ D.op ⋙ e.inverse) :
    e.functor ⋙ D.op ⋙ e.inverse ≅ D.inv :=
  (adjunctionOfDualSelfAdjunction D e a).rightAdjointUniq D.asEquivalence.toAdjunction

/-- An autoequivalence `D` with `D ⋙ e.functor ⊣ D.op ⋙ e.inverse` and
`e.inverse ⋙ D ≅ D.op ⋙ e.inverse` satisfies `D ⋙ D ≅ 𝟭`. -/
theorem involutive_of_dualSelfAdjunction (D : C ⥤ C) [D.IsEquivalence] (e : C ≌ Cᵒᵖ)
    (a : D ⋙ e.functor ⊣ D.op ⋙ e.inverse) (c : e.inverse ⋙ D ≅ D.op ⋙ e.inverse) :
    Nonempty (D ⋙ D ≅ 𝟭 C) := by
  let s : e.functor ⋙ D.op ⋙ e.inverse ≅ D :=
    Functor.isoWhiskerLeft e.functor c.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.unitIso.symm D ≪≫ D.leftUnitor
  exact ⟨Functor.isoWhiskerLeft D (s.symm ≪≫ invIsoOfDualSelfAdjunction D e a) ≪≫
    D.asEquivalence.unitIso.symm⟩

/-- An autoequivalence `D` with `D ⋙ e.functor ⊣ D.op ⋙ e.inverse` and
`D ⋙ D ≅ 𝟭` satisfies `e.inverse ⋙ D ≅ D.op ⋙ e.inverse`. -/
theorem commutation_of_dualSelfAdjunction (D : C ⥤ C) [D.IsEquivalence] (e : C ≌ Cᵒᵖ)
    (a : D ⋙ e.functor ⊣ D.op ⋙ e.inverse) (d : D ⋙ D ≅ 𝟭 C) :
    Nonempty (e.inverse ⋙ D ≅ D.op ⋙ e.inverse) := by
  let t : D.inv ≅ D :=
    D.inv.leftUnitor.symm ≪≫ Functor.isoWhiskerRight d.symm D.inv ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft D D.asEquivalence.unitIso.symm ≪≫
      D.rightUnitor
  let r := invIsoOfDualSelfAdjunction D e a ≪≫ t
  exact ⟨(Functor.isoWhiskerLeft e.inverse r).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _⟩

namespace RationalPointFamily

open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- Natural involutivity of the connected Aubert functor on finite-length
representations is equivalent to its natural commutation with the smooth
contragredient there. -/
theorem rationalAubertFunctorInvolutivity_iff_contragredientCommutation :
    RationalAubertFunctorInvolutivityStatement.{u, v} ↔
      RationalAubertContragredientNaturalCommutationStatement.{u, v} := by
  constructor
  · intro hd k _ _ _ _ G hG T i ν hi hν _
    let := hG.isAffineHom
    let : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let : Smooth G.X.hom := hG.smooth
    let : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
    let P := finiteLengthProperty.{u, max (u + 1) v} (RationalPoint k G.X)
    let A := rationalAubertAction.{u, v} hG i ν hi hν
    have := rationalAubertAction_isEquivalence.{u, v} hG i ν hi hν rationalAubertExact
    let e := rationalFiniteLengthContragredientEquivalence.{u, max (u + 1) v} hG
    have hD := rationalAubertFunctor_preservesFiniteLength.{u, v} hG i ν hi hν
    obtain ⟨d⟩ : Nonempty (A ⋙ A ≅ 𝟭 P.FullSubcategory) :=
      (nonempty_finiteLengthAction_comp_iso_iff _ hD).mpr (hd k G hG T i ν hi hν)
    obtain ⟨c⟩ := commutation_of_dualSelfAdjunction A e
      (rationalAubertDualAdjunction.{u, v} hG i ν hi hν) d
    exact (nonempty_finiteLengthContragredient_comp_iso_iff
      (rationalPointsContragredientFiniteLength.{u, max (u + 1) v} k G hG) _ hD).mp ⟨c⟩
  · intro hc k _ _ _ _ G hG T i ν hi hν _
    let := hG.isAffineHom
    let : TopologicalSpace (RationalPoint k G.X) := pointTopology
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    let : Smooth G.X.hom := hG.smooth
    let : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
    let A := rationalAubertAction.{u, v} hG i ν hi hν
    have := rationalAubertAction_isEquivalence.{u, v} hG i ν hi hν rationalAubertExact
    let e := rationalFiniteLengthContragredientEquivalence.{u, max (u + 1) v} hG
    have hD := rationalAubertFunctor_preservesFiniteLength.{u, v} hG i ν hi hν
    obtain ⟨c⟩ : Nonempty (e.inverse ⋙ A ≅ A.op ⋙ e.inverse) :=
      (nonempty_finiteLengthContragredient_comp_iso_iff
        (rationalPointsContragredientFiniteLength.{u, max (u + 1) v} k G hG) _ hD).mpr
        (hc k G hG T i ν hi hν)
    obtain ⟨d⟩ := involutive_of_dualSelfAdjunction A e
      (rationalAubertDualAdjunction.{u, v} hG i ν hi hν) c
    exact (nonempty_finiteLengthAction_comp_iso_iff _ hD).mp ⟨d⟩

end RationalPointFamily

end Langlands.Aubert.General
