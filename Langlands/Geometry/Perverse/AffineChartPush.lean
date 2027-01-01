import Langlands.Geometry.Perverse.KummerBoundary
import WeilConjectures.TraceFormula.KunnethVerdierOpen
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedComplement
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl

/-! # Compact pushforward by an affine chart and vanishing on its complement -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar k).Prime]
  {V Z : Over (Spec (.of k))} [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "P" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleLowerStar ℓ
local notation "S" => boundedConstructibleLowerShriek ℓ

private def restrictExtension (m : V ⟶ Z) [IsOpenImmersion m.left] (B : Db ℓ V.left) :
    ((P) m).obj (((S) m).obj B) ≅ B :=
  ((P) m).mapIso ((boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek_padicAlgCl ℓ m).app B) ≪≫
    (asIso ((boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction Λ ℓ m).unit.app B)).symm

set_option maxHeartbeats 1000000 in
private def cleanChart (m : V ⟶ Z) [IsOpenImmersion m.left] (B : Db ℓ V.left)
    (h : IsZero (((P) (overClosedComplement m)).obj (((R) m).obj B))) :
    ((S) m).obj B ≅ ((R) m).obj B := by
  let A := ((S) m).obj B
  let adj := boundedConstructibleUpperStarLowerStarAdjunction ℓ m
  let e := ((R) m).mapIso (restrictExtension m B)
  have : QuasiCompact m.left := by
    have : QuasiCompact (m.left ≫ Z.hom) := by rw [m.w]; infer_instance
    exact QuasiCompact.of_comp m.left Z.hom
  have : IsIso (adj.unit.app A) := by
    refine isIso_of_isIso_boundedConstructibleUpperStar_map_of_isCompl Λ ℓ
      (overClosedComplement m) m (isCompl_range_overClosedComplement m) _ ?_ ?_
    · rw [← isIso_comp_right_iff _ (adj.counit.app (((P) m).obj A))]
      erw [adj.left_triangle_components A]
      exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
    · have h₁ := zeroPullExtension m _ (isCompl_range_overClosedComplement m).disjoint.symm B
      have h₂ := h.of_iso (((P) (overClosedComplement m)).mapIso e)
      exact ⟨⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩
  exact asIso (adj.unit.app A) ≪≫ e

variable {U Y : Over (Spec (.of k))} [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
  [IsSeparated U.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1200000 in
private lemma zeroOnChartBoundary (m : V ⟶ Z) [IsOpenImmersion m.left] (i : Y ⟶ Z)
    [IsOpenImmersion i.left] (n : U ⟶ V) [IsOpenImmersion n.left] (j : U ⟶ Y)
    (c : IsPullback n j m i) (hc : Set.range i.left.base ∪ Set.range m.left.base = Set.univ)
    (B : Db ℓ U.left)
    (hz : ∀ {T : Over (Spec (.of k))} [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
      [IsSeparated T.hom] (a : T ⟶ Y), Disjoint (Set.range j.left.base) (Set.range a.left.base) →
        IsZero (((P) a).obj (((R) j).obj B))) :
    IsZero (((P) (overClosedComplement m)).obj (((R) m).obj (((S) n).obj B))) := by
  let t := overClosedComplement m
  have ht := (isCompl_range_overClosedComplement m).disjoint
  have hsub : Set.range t.left.base ⊆ Set.range i.left.base := by
    intro x hx
    have hx' : x ∈ Set.range i.left.base ∪ Set.range m.left.base := by rw [hc]; trivial
    exact hx'.resolve_right (Set.disjoint_left.mp ht hx)
  obtain ⟨a, ha⟩ := liftOverOpen i t hsub
  have hd : Disjoint (Set.range j.left.base) (Set.range a.left.base) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
    have he : a.left ≫ i.left = t.left := congrArg (·.left) ha
    have he' : n.left ≫ m.left = j.left ≫ i.left := congrArg (·.left) c.w
    apply Set.disjoint_left.mp ht (Set.mem_range_self w)
    refine ⟨n.left u, ?_⟩
    change (n.left ≫ m.left) u = t.left w
    rw [he', ← he, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw]
  let e := smoothBaseChangeIso c (((S) n).obj B) ≪≫ ((R) j).mapIso (restrictExtension n B)
  change IsZero (((P) t).obj _)
  rw [← ha]
  exact (hz a hd).of_iso ((boundedConstructibleUpperStarComp Λ ℓ a i).app _ ≪≫ ((P) a).mapIso e)

variable [Fintype k] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]

set_option maxHeartbeats 1200000 in
/-- Two open charts `Y,V` cover a proper `X`-scheme `Z`, and `V` is affine over `X`.
A complex on their overlap with vanishing direct image along `Y` off the overlap
has compact pushforward of nonpositive middle degree if it has nonpositive middle degree. -/
lemma le_chartShriek (π : Z ⟶ X) [IsProper π.left] (m : V ⟶ Z) [IsOpenImmersion m.left]
    [IsAffineHom (m ≫ π).left] [LocallyOfFiniteType (m ≫ π).left]
    (i : Y ⟶ Z) [IsOpenImmersion i.left] (n : U ⟶ V) [IsOpenImmersion n.left] (j : U ⟶ Y)
    (c : IsPullback n j m i) (hc : Set.range i.left.base ∪ Set.range m.left.base = Set.univ)
    {B : Db ℓ U.left} (h : le ℓ U.left 0 B)
    (hz : ∀ {T : Over (Spec (.of k))} [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
      [IsSeparated T.hom] (a : T ⟶ Y), Disjoint (Set.range j.left.base) (Set.range a.left.base) →
        IsZero (((P) a).obj (((R) j).obj B))) :
    le ℓ X.left 0 (((S) (j ≫ i ≫ π)).obj B) := by
  let A := ((S) n).obj B
  have ha : le ℓ V.left 0 A := le_smoothShriek n 0 (by simpa using h)
  have hs : PushStable ℓ (m ≫ π).left := boundedConstructible_rightDerivedLowerStar_obj ℓ (m ≫ π)
  have hp : le ℓ X.left 0 (((R) (m ≫ π)).obj A) :=
    affineUpper k (.inl inferInstance) ℓ Fact.out _ _ X.hom (m ≫ π).left hs _ 0 ha
  let e := cleanChart m A (zeroOnChartBoundary m i n j c hc B hz)
  rw [← Category.assoc, ← c.w, Category.assoc]
  apply (le ℓ X.left 0).prop_of_iso _ hp
  symm
  exact (boundedConstructibleLowerShriekComp_padicAlgCl ℓ n (m ≫ π)).app B ≪≫
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ m π).app A ≪≫
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ π).app _ ≪≫
    ((R) π).mapIso e ≪≫ (boundedConstructibleLowerStarComp ℓ m π).app A

end Langlands.Geometry.Perverse.WeightAmplification
