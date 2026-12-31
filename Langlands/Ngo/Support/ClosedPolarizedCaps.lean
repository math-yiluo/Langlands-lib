import Langlands.Ngo.Support.ChevalleyPolarizedCaps
import Langlands.Ngo.Support.RationalCapPoint
import Langlands.Ngo.Support.FibrationGeometry
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.LocallyProjective

/-! # Polarized cap models on the closed fibres of a projective family -/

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

/-- The kernel on ordinary degree minus one of the geometric push to the
abelian quotient is the radical at the corresponding rational point. -/
def HasRationalRadical (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S P P₀ D : Over (Spec (.of K))}
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [LocallyOfFiniteType P₀.hom] [QuasiCompact P₀.hom] [IsSeparated P₀.hom]
    [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
    {f : P ⟶ S} {r : point K ⟶ S} {h : P₀ ⟶ P}
    (sf : IsPullback h (toPoint P₀) f r) (d e : ℕ) (q : P₀ ⟶ D)
    (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj (relativeHomology ℓ f d))) : Prop :=
  let H := relativeHomology ℓ f d
  ∃ z, IsRelativeTraceComparison ℓ sf d z ∧
    ∃ v, IsHomologyPush ℓ (comp_toPoint q) d e v ∧
      ∃ B, IsGeometricFiberPairing ℓ S.left _ ω (r.left (closedPoint K)) B ∧
        ∀ hy : (r.left.residueFieldMap (closedPoint K)).hom.IsIntegral,
          let θ := capSections.residueIso ℓ r.left (closedPoint K) hy
          LinearMap.ker B = LinearMap.ker (((compareStalk ℓ r.left θ (-1)).hom.app H ≫
            (stalk ℓ (point K).left (closedPoint K) (-1)).map (relativeHomologyMap ℓ sf d z ≫ v)).hom)

/-- The radical quotient and a product model for its cap generators. -/
def HasPolarizedCapModelAt {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    {H A : Db ℓ X} (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)) (x : X) : Prop :=
  ∃ (V : Type (u+1)) (_ : AddCommGroup V) (_ : Module (PadicAlgCl ℓ) V)
    (q : (fiber ℓ X x).obj ((ordinary ℓ X (-1)).obj H) →ₗ[PadicAlgCl ℓ] V),
    IsRadicalProjection ω x q ∧ HasCapProductModel c x q

/-- One geometric action works at every closed point, given the Chevalley
and radical conditions and the top Chern power test on the abelian quotients. -/
def ClosedPolarizedCapsStatement : Prop :=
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
    (∀ r : point K ⟶ S,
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
        HasRationalRadical ℓ (P₀ := P₀.X) sg d e π.toMul.hom.hom ω) →
    ∀ x : S.left, IsClosed ({x} : Set S.left) →
      HasPolarizedCapModelAt (actionIntegral ℓ g d b) ω x

end Langlands.Ngo.Support
