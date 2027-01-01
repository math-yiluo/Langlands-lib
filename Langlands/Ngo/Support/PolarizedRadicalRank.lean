import Langlands.Ngo.Support.RationalRadicalRank
import Langlands.Ngo.Support.AffineDimensionOpen

/-! # Rank of polarized homology along the affine dimension strata -/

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

/-- On each rational fibre, require connectedness and a Chevalley quotient
realizing the radical by its homology push, with nonvanishing of the top
Chern power for ample bundles on that quotient. -/
def HasRationalChevalleyModels (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (P : CommGroupScheme S.left) (d : ℕ) [SmoothOfRelativeDimension d P.X.hom]
    [QuasiCompact P.X.hom] [IsSeparated P.X.hom]
    [LocallyOfFiniteType ((Over.map S.hom).obj P.X).hom]
    [QuasiCompact ((Over.map S.hom).obj P.X).hom] [IsSeparated ((Over.map S.hom).obj P.X).hom]
    (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj
      (relativeHomology ℓ (relativeStructure S P.X) d))) : Prop :=
  let g := relativeStructure S P.X
  letI : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d P.X.hom
  ∀ r : point K ⟶ S,
    let P₀ := (CommGroupScheme.baseChange r.left).obj P
    letI : LocallyOfFiniteType P₀.X.hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd P.X.hom r.left))
    letI : QuasiCompact P₀.X.hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd P.X.hom r.left))
    letI : IsSeparated P₀.X.hom := inferInstanceAs (IsSeparated (Limits.pullback.snd P.X.hom r.left))
    GeometricallyConnected P₀.X.hom ∧
    ∃ (B : AbelianScheme (Spec (.of K))) (e : ℕ) (π : P₀ ⟶ B.toCommGroupScheme),
      B.HasRelativeDimension e ∧ AbelianScheme.IsGeometricChevalleyQuotient P₀ B π ∧
      (∀ D : LineBundle B.X.left, D.IsAmple →
        ∃ s : CupTwistIso ℓ B.X, cupChernPower ℓ B.X s D e ≠ 0) ∧
      ∃ sg : IsPullback (actionFiberInclusion r P.X) (toPoint P₀.X) g r,
        HasRationalRadical ℓ (P₀ := P₀.X) sg d e π.toMul.hom.hom ω

/-- The quotient by the radical has twice the dimension of the abelian part
at every point of the stratum, for any presentation by a radical projection. -/
def PolarizedRadicalRankStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [TopologicalSpace.NoetherianSpace S.left]
    (P : CommGroupScheme S.left) (d : ℕ) [SmoothOfRelativeDimension d P.X.hom]
    [QuasiCompact P.X.hom] [IsSeparated P.X.hom],
    let F := Over.map S.hom
    let g := relativeStructure S P.X
    letI : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d P.X.hom
    letI : LocallyOfFiniteType (F.obj P.X).hom :=
      inferInstanceAs (LocallyOfFiniteType (P.X.hom ≫ S.hom))
    letI : QuasiCompact (F.obj P.X).hom := inferInstanceAs (QuasiCompact (P.X.hom ≫ S.hom))
    letI : IsSeparated (F.obj P.X).hom := inferInstanceAs (IsSeparated (P.X.hom ≫ S.hom))
    let T := (ordinary ℓ S.left (-1)).obj (relativeHomology ℓ g d)
    ∀ ω : CondensedQbarPairing ℓ S.left T, IsAlternatingCoefficientPairing ℓ S.left T ω →
    HasRationalChevalleyModels ℓ P d ω →
    ∀ (x : S.left) (δ : ℕ), AbelianScheme.HasAffineDimensionAt P x δ →
      HasRadicalQuotientRank ω x (2 * (d - δ)) ∧
      ∀ (V : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
        (q : (fiber ℓ S.left x).obj T →ₗ[PadicAlgCl ℓ] V), IsRadicalProjection ω x q →
        Module.Finite (PadicAlgCl ℓ) V ∧ Module.finrank (PadicAlgCl ℓ) V = 2 * (d - δ)

end Langlands.Ngo.Support
