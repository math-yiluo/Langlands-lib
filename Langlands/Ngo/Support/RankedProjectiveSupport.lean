import Langlands.Ngo.Support.RankedSupportGeometry

/-! # Supports of summands of a projective direct image with polarized cap action -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj ENat CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

set_option maxHeartbeats 1800000

/-- One geometric action works for all compatible projectors. The generic
geometry precedes the use of symmetry in the chosen summand. -/
def RankedProjectiveSupportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left] [IrreducibleSpace S.left]
    (P : CommGroupScheme S.left) (Y W : Over S.left) (a : SchemeAction P.toGrp Y)
    (p : W ⟶ P.X) (q : W ⟶ Y) (s d : ℕ)
    [QuasiCompact P.X.hom] [IsSeparated P.X.hom] (hg : ProjectivePureFibrationGeometry P Y a d)
    (hp : IsPullback p.left q.left P.X.hom Y.hom), topologicalKrullDim S.left = (s : ℕ∞) →
    let F := Over.map S.hom
    let g := relativeStructure S P.X
    let f := relativeStructure S Y
    let m := F.map (a.act p q)
    letI : SmoothOfRelativeDimension d P.X.hom := hg.2.2.2.1
    letI : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d P.X.hom
    letI : LocallyOfFiniteType (F.obj P.X).hom :=
      inferInstanceAs (LocallyOfFiniteType (P.X.hom ≫ S.hom))
    letI : QuasiCompact (F.obj P.X).hom := inferInstanceAs (QuasiCompact (P.X.hom ≫ S.hom))
    letI : IsSeparated (F.obj P.X).hom := inferInstanceAs (IsSeparated (P.X.hom ≫ S.hom))
    letI : IsProper Y.hom := hg.1.isProper
    letI : IsProper p.left := MorphismProperty.of_isPullback (P := @IsProper) hp.flip hg.1.isProper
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
    let c := actionIntegral ℓ g d b
    ∀ (h : HasMiddleCut ℓ S.left 0) (V : Scheme.{u}) (j : V ⟶ S.left) [IsOpenImmersion j]
      (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj H)),
      IsAlternatingCoefficientPairing ℓ S.left _ ω → HasRationalChevalleyModels ℓ P d ω →
      SplitPerverseDegrees ℓ h A → VanishingSteps ℓ S.left h A →
      (∀ x ∈ Set.range j.base, ∀ z : ℕ, topologicalKrullDim (closure ({x} : Set S.left)) = (z : ℕ∞) →
        HasShiftedCapChart h A x (-(z : ℤ))) →
      ∀ (C : Db ℓ S.left) (e : Retract C A), b ≫ U.map (e.r ≫ e.i) = U.map (e.r ≫ e.i) ≫ b →
        HasSimpleColumnTests S.hom h c e ω j →
        ∀ (n : ℤ) (T : Heart ℓ S.left), IsSupportFactor ℓ T ((perverseCohomology ℓ S.left h n).obj C) →
          (closedSupport ℓ T.obj ∩ Set.range j.base).Nonempty →
          SupportGeometryAtGeneric ℓ h C P (closedSupport ℓ T.obj) s d ∧
          (SectorSymmetry ℓ h C s d →
            SchemeSupportAt ℓ P ((ordinary ℓ S.left (2 * (d : ℤ))).obj C) (closedSupport ℓ T.obj))

end Langlands.Ngo.Support
