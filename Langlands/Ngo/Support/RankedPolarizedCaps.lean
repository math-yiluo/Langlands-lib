import Langlands.Ngo.Support.PolarizedRadicalRank
import Langlands.Ngo.Support.CapModelClosedTest

/-! # The polarized cap action at arbitrary points of the base -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

set_option maxHeartbeats 1800000

/-- The projection used for the cap generators has the prescribed rank.
The same projection is used for the action of the residue Galois group. -/
def HasRankedCapModelAt {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A : Db ℓ X} (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (x : X) (n : ℕ) : Prop :=
  ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
    (q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V),
    IsRadicalProjection ω x q ∧ IsPolarizedResidueQuotient x q ∧
    Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = n ∧ HasCapProductModel c x q

/-- One geometric action provides product models at every point of the
base, with the rank given by the affine dimension at that point. -/
def RankedPolarizedCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left]
    (P : CommGroupScheme S.left) (Y W : Over S.left) (a : SchemeAction P.toGrp Y)
    (p : W ⟶ P.X) (q : W ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d P.X.hom]
    [QuasiCompact P.X.hom] [IsSeparated P.X.hom] (hg : StacksIsProjective Y.hom)
    (hp : IsPullback p.left q.left P.X.hom Y.hom), a.HasAffineStabilizers →
    let F := Over.map S.hom
    let g := relativeStructure S P.X
    let f := relativeStructure S Y
    let m := F.map (a.act p q)
    letI : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d P.X.hom
    letI : LocallyOfFiniteType (F.obj P.X).hom :=
      inferInstanceAs (LocallyOfFiniteType (P.X.hom ≫ S.hom))
    letI : QuasiCompact (F.obj P.X).hom := inferInstanceAs (QuasiCompact (P.X.hom ≫ S.hom))
    letI : IsSeparated (F.obj P.X).hom := inferInstanceAs (IsSeparated (P.X.hom ≫ S.hom))
    letI : IsProper Y.hom := hg.isProper
    letI : IsProper p.left := MorphismProperty.of_isPullback (P := @IsProper) hp.flip hg.isProper
    letI : LocallyOfFiniteType (F.obj W).hom := by
      change LocallyOfFiniteType (W.hom ≫ S.hom)
      rw [← Over.w p]
      infer_instance
    letI : QuasiCompact (F.obj W).hom := by
      change QuasiCompact (W.hom ≫ S.hom)
      rw [← Over.w p]
      infer_instance
    letI : IsSeparated (F.obj W).hom := by
      change IsSeparated (W.hom ≫ S.hom)
      rw [← Over.w p]
      infer_instance
    letI : LocallyOfFiniteType (F.obj Y).hom :=
      inferInstanceAs (LocallyOfFiniteType (Y.hom ≫ S.hom))
    letI : QuasiCompact (F.obj Y).hom := inferInstanceAs (QuasiCompact (Y.hom ≫ S.hom))
    letI : IsSeparated (F.obj Y).hom := inferInstanceAs (IsSeparated (Y.hom ≫ S.hom))
    letI : IsProper f.left := inferInstanceAs (IsProper Y.hom)
    let A := relativeCompact ℓ f
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∃ (sq : IsPullback (F.map p) (F.map q) g f) (sa : IsPullback (F.map p) m g f)
      (b : U.obj A ⟶ U.obj A), IsGeometricAction ℓ sq sa b ∧ IsIso b ∧
    let H := relativeHomology ℓ g d
    ∀ ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj H),
    IsAlternatingCoefficientPairing ℓ S.left _ ω → HasRationalChevalleyModels ℓ P d ω →
    ∀ (x : S.left) (δ : ℕ), AbelianScheme.HasAffineDimensionAt P x δ →
      HasRankedCapModelAt (actionIntegral ℓ g d b) ω x (2 * (d - δ))

end Langlands.Ngo.Support
