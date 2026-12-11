import Langlands.Geometry.EtaleFirstLegFrobeniusContraction
import WeilConjectures.TraceFormula.LocalTermPoint
import WeilConjectures.TraceFormula.ProperPushforward

/-! # Fixed loci under restriction to an open in the support -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Correspondence

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]
  {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
  {c : Correspondence ℓ K} {W : c.C.left.Opens}

theorem restrictSupport_support (c : Correspondence ℓ K) (W : c.C.left.Opens) :
    (c.restrictSupport W).support = c.supportOpenInclusion W ≫ c.support := by
  apply prod.hom_ext
  · rw [support_fst, Category.assoc, support_fst]
    rfl
  · rw [support_snd, Category.assoc, support_snd]
    rfl

namespace FixedLocus

variable (F : c.FixedLocus) (G : (c.restrictSupport W).FixedLocus)

/-- The map from the fixed locus over the support open to the original fixed locus. -/
def restrictSupportMap : G.F ⟶ F.F :=
  Fork.IsLimit.lift F.isLimit (G.ι ≫ c.supportOpenInclusion W) (by
    rw [Category.assoc, Category.assoc]
    exact G.w)

@[reassoc (attr := simp)]
theorem restrictSupportMap_ι :
    F.restrictSupportMap G ≫ F.ι = G.ι ≫ c.supportOpenInclusion W :=
  F.lift_ι _ _

@[reassoc]
theorem restrictSupportMap_d : F.restrictSupportMap G ≫ F.d = G.d := by
  change F.restrictSupportMap G ≫ F.ι ≫ c.c₁ =
    G.ι ≫ c.supportOpenInclusion W ≫ c.c₁
  rw [← Category.assoc, restrictSupportMap_ι, Category.assoc]

/-- Formation of a fixed locus commutes with restriction to an open in the support. -/
def RestrictSupportFixedLocusStatement : Prop :=
  IsPullback G.ι (F.restrictSupportMap G) (c.supportOpenInclusion W) F.ι

theorem isPullback_restrictSupportMap : F.RestrictSupportFixedLocusStatement G := by
  have h := G.isPullback
  rw [restrictSupport_support, ← F.restrictSupportMap_d G] at h
  exact h.of_bot (F.restrictSupportMap_ι G).symm F.isPullback

instance isOpenImmersion_restrictSupportMap : IsOpenImmersion (F.restrictSupportMap G).left := by
  have h : IsPullback G.ι (F.restrictSupportMap G) (c.supportOpenInclusion W) F.ι :=
    F.isPullback_restrictSupportMap G
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) (h.map (Over.forget _))
    (inferInstanceAs (IsOpenImmersion W.ι))

theorem liftPoint_restrictSupportMap {y : c.FixedRationalPoints}
    {z : RationalPoint (c.restrictSupport W).C} (hz : z ≫ c.supportOpenInclusion W = y.1)
    (hz' : z ≫ (c.restrictSupport W).c₁ = z ≫ (c.restrictSupport W).c₂) :
    G.liftPoint z hz' ≫ F.restrictSupportMap G = F.liftPoint y.1 y.2 := by
  apply F.hom_ext
  rw [Category.assoc, restrictSupportMap_ι, ← Category.assoc, liftPoint_ι, liftPoint_ι, hz]

end FixedLocus

end Correspondence

end AlgebraicGeometry.ProEtale.CondensedRing
