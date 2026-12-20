import Langlands.Geometry.Perverse.WeilExtVanishing
import Langlands.Geometry.Perverse.WeilPointVanishingProof
import Langlands.Geometry.Perverse.WeilVanishingProof

/-! # Two cohomology groups controlling derived Weil maps -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

private lemma vanish_by_adj {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {A : C} {K M : D} (s : L.obj A ≅ K)
    (h : ∀ g : A ⟶ R.obj M, g = 0) (f : K ⟶ M) : f = 0 := by
  apply (cancel_epi s.hom).mp
  apply (adj.homEquiv A M).injective
  exact (h _).trans (h _).symm

attribute [local instance 1100] CategoryTheory.instOverClass

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))]

private lemma unit_vanish [QuasiSeparated (X ↘ Spec (.of k))] (N : WeilComplex k ℓ X)
    (h₀ : ∀ x, (N.cohomology 0).frobenius x = x → x = 0)
    (h₁ : ∀ x, (N.cohomology (-1)).frobenius x = x → x = 0) :
    ∀ f : WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X) ⟶ N, f = 0 := by
  let a := X ↘ Spec (.of k)
  let A := WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ (Spec (.of k)))
  let s : (WeilComplex.upperStar a).obj A ≅
      WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X) :=
    (WeilSheaf.toComplexCompUpperStarIso a).app _ ≪≫
      WeilSheaf.toComplex.mapIso (WeilSheaf.upperStarAdicConstantIso a)
  exact vanish_by_adj (WeilComplex.upperStarDerivedLowerStarAdjunction a) s
    (weilPointVanishing k ℓ ((WeilComplex.derivedLowerStar a).obj N) h₀ h₁)

open ProEtaleWeilSheaf

variable [IsSeparated (X ↘ Spec (.of k))]

local instance (priority := 20000) : HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

set_option maxHeartbeats 600000 in
private lemma internal_vanish (K M : WeilComplex k ℓ X)
    (h₀ : ∀ x, ((weilHom K M).cohomology 0).frobenius x = x → x = 0)
    (h₁ : ∀ x, ((weilHom K M).cohomology (-1)).frobenius x = x → x = 0)
    (f : K ⟶ M) : f = 0 := by
  let C := nativeDerivedClosedComparison k ℓ X
  let := C.weilClosed.monoidal
  let A := WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X)
  let s : (tensorRight K.obj).obj A.obj ≅ K.obj :=
    (tensorRight K.obj).mapIso C.weilUnit.symm ≪≫ λ_ K.obj
  apply ObjectProperty.hom_ext
  refine vanish_by_adj (C.weilClosed.adjunction K.obj) s ?_ f.hom
  intro g
  let e := (C.homModels.nativeModel M.obj).app (op K.obj)
  let m : A ⟶ weilHom K M := ObjectProperty.homMk (g ≫ e.hom)
  have hm : g ≫ e.hom = 0 := congrArg (fun z : A ⟶ weilHom K M ↦ z.hom)
    (unit_vanish (weilHom K M) h₀ h₁ m)
  exact (cancel_mono e.hom).mp (hm.trans zero_comp.symm)

theorem weilExtVanishing : WeilExtVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  refine ⟨fun N ↦ unit_vanish N, fun K M ↦
    ⟨internal_vanish K M, fun ι v w i hK hM hgap ↦ ?_⟩⟩
  have h := (tensorWeights k ℓ X ι v (w + i) K (M⟦i⟧) hK).2 (weilWeightGE_shift hM i)
  exact internal_vanish K (M⟦i⟧) ((h.2 0).2 (by push_cast; linarith))
    ((h.2 (-1)).2 (by push_cast; linarith))

end Langlands.Geometry.Perverse
