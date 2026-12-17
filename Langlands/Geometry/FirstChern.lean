import Langlands.Geometry.DerivedChern
import Langlands.Geometry.ProEtaleKummerProof
import WeilConjectures.SmoothPurity.TateTwistPullback
import WeilConjectures.TateTwist.IntegralReduction

/-! # First Chern class in the bounded constructible category -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

open Perverse

attribute [local instance 100001] RationalChern.derived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

omit [Fact (ringChar k).Prime] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] in
/-- The structural map makes the Kummer sequence exact when `ℓ` differs from the characteristic. -/
lemma firstChern_exact : (ProEtaleKummer.sequence X.left ℓ).ShortExact := by
  have := neZero_natCast_of_ringChar_ne ℓ (k := k)
  exact ProEtaleKummer.shortExact X.left ℓ (Fact.out : ℓ.Prime).pos
    (by simpa using isUnit_natCast_pow_of_neZero ℓ 1 X.hom)

/-- The Kummer first Chern class of a line bundle, with its Tate twist. -/
def firstChern (L : X.left.Pic) : 𝟙_ (Db ℓ X.left) ⟶ boundedConstructibleTateTwist ℓ X 1 2 :=
  ⟨DerivedChern.chern ℓ X.left (firstChern_exact ℓ X) L⟩

/-- Additivity for tensor products and naturality in the bounded constructible category. -/
def FirstChernStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    (∀ L M : X.left.Pic, firstChern ℓ X (L * M) = firstChern ℓ X L + firstChern ℓ X M) ∧
    ∀ (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
      (g : Y ⟶ X) (L : X.left.Pic),
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).map (firstChern ℓ X L) ≫
          (boundedConstructibleUpperStarTateTwistIso ℓ g 1 2).hom =
        (Functor.Monoidal.εIso (boundedConstructibleUpperStar
          (Profinite.padicAlgClRingObj ℓ) ℓ g)).inv ≫ firstChern ℓ Y (Scheme.Pic.map g.left L)

end Langlands.Geometry
