import Langlands.Geometry.Perverse.ArithmeticExtensions
import WeilConjectures.DeligneLaumon.Reduction.Weights
import WeilConjectures.WeilSheaf.LowerShriekPackage

/-! # Transporting distinguished triangles and weight bounds to the arithmetic category -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Langlands.Henniart.Laumon AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj CategoryTheory.Pretriangulated.Opposite ZeroObject

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

section

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma extensionStable_mk (P : ObjectProperty C)
    (hz : ∀ Z, IsZero Z → P Z)
    (hi : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)
    (ht : ∀ T : Triangle C, T ∈ distTriang C → P T.obj₁ → P T.obj₃ → P T.obj₂) :
    ExtensionStable P := by
  have : P.IsClosedUnderIsomorphisms := ⟨hi⟩
  exact ⟨⟨0, isZero_zero _, hz 0 (isZero_zero _)⟩, this,
    ObjectProperty.IsTriangulatedClosed₂.mk' ht⟩

lemma ExtensionStable.inf {P Q : ObjectProperty C}
    (hp : ExtensionStable P) (hq : ExtensionStable Q) : ExtensionStable (P ⊓ Q) := by
  obtain ⟨_, _, _⟩ := hp
  obtain ⟨_, _, _⟩ := hq
  exact extensionStable_mk (P ⊓ Q)
    (fun _ h ↦ ⟨P.prop_of_isZero h, Q.prop_of_isZero h⟩)
    (fun e h ↦ ⟨P.prop_of_iso e h.1, Q.prop_of_iso e h.2⟩)
    (fun T ht a b ↦ ⟨P.ext_of_isTriangulatedClosed₂ T ht a.1 b.1,
      Q.ext_of_isTriangulatedClosed₂ T ht a.2 b.2⟩)

private lemma triangulatedOfComparison
    {D E : Type*} [Category* D] [Category* E]
    [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
    [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    (hf : G.FullyFaithful) (e : F ⋙ G ≅ H)
    [G.CommShift ℤ] [G.IsTriangulated] [H.CommShift ℤ] [H.IsTriangulated] :
    ∃ _ : F.CommShift ℤ, F.IsTriangulated := by
  have := hf.full
  have := hf.faithful
  let c := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact ⟨c, (Functor.isTriangulated_iff_comp_right e).mpr inferInstance⟩

end

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

local instance (priority := 31000) extensionCondensedDerived {Y : Scheme.{u}}
    (s : Y ⟶ Spec (.of k)) :
    HasDerivedCategory.{u + 1} (Endofunctor.IsoAlgebra
      (CondensedRing.lowerStar (Profinite.padicAlgClRingObj ℓ)
        s.geometricGaloisFrobenius.asIso.inv)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 31000) extensionWeilDerived : HasDerivedCategory.{u + 1}
    (ProEtaleWeilSheaf k ℓ X.left) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

lemma weilRealization_triangulated :
    ∃ _ : (weilRealization k ℓ X).CommShift ℤ, (weilRealization k ℓ X).IsTriangulated := by
  let hf := (WeilComplex.objectProperty k ℓ X.left).fullyFaithfulι.comp
    (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ X.left).fullyFaithfulFunctor
  let e := WeilComplex.finiteBaseNativeDescentComparison (k₀ := k) (l := ℓ) (X := X.left)
  have ht := triangulatedOfComparison hf e
  exact ht

theorem arithmeticExtensions : ArithmeticExtensionsStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  obtain ⟨c, hc⟩ := weilRealization_triangulated ℓ X
  refine ⟨⟨c, hc⟩, fun ι w ↦ ?_⟩
  let R := weilRealization k ℓ X
  have hle : ExtensionStable (ArithmeticWeightLE ι w X) := by
    refine extensionStable_mk _ (fun _ h ↦ ?_) (fun e h ↦ ?_) (fun T ht a b ↦ ?_)
    · exact WeilComplex.isMixedOfWeightsAtMost_of_isZero (R.map_isZero h) _
    · exact WeilComplex.IsMixedOfWeightsAtMost.of_iso (R.mapIso e) h
    · exact WeilComplex.IsMixedOfWeightsAtMost.of_distTriang _ (R.map_distinguished T ht) a b
  have hge : ExtensionStable (ArithmeticWeightGE ι w X) := by
    have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
      (X.left ↘ Spec (.of k))
    obtain ⟨d, hd⟩ := WeilComplex.exists_commShift_isTriangulated_verdierDual k ℓ X.left
    let D := WeilComplex.verdierDual k ℓ X.left
    refine extensionStable_mk _ (fun _ h ↦ ?_) (fun e h ↦ ?_) (fun T ht a b ↦ ?_)
    · exact WeilComplex.isMixedOfWeightsAtMost_of_isZero (D.map_isZero (R.map_isZero h).op) _
    · exact WeilComplex.IsMixedOfWeightsAtMost.of_iso (D.mapIso (R.mapIso e).symm.op) h
    · exact WeilComplex.IsMixedOfWeightsAtMost.of_distTriang _
        (D.map_distinguished _ (op_distinguished _ (R.map_distinguished T ht))) b a
  exact ⟨hle, hge, hle.inf hge⟩

end Langlands.Geometry.Perverse
