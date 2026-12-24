import Langlands.Ngo.Hitchin.CameralPicardDefect

/-! # A geometric generic point criterion for the normalized comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
open DeltaCodimension
attribute [local instance] finite_weylGroup

open Langlands.GroupScheme.IntegralModel

/-- The normalized diagram on points over an algebraic closure of the
Laurent series field, together with the integral tangent comparison. -/
def IsCameralDiscMapOnGenericPoints {Ω : Type u} [Field Ω]
    {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (f : G ⟶ H) : Prop :=
  ∃ (_ : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α))
    (g : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (Local.cameralAction α)
      (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (Local.normalizedAction α)
      (Local.characterAction P)),
    FixedWeil.TangentComparison g ∧
    let A := CommAlgCat.of (CommRingCat.of (PowerSeries Ω)) (AlgebraicClosure (LaurentSeries Ω))
    ∀ x : affinePoints G.toGrp A, x ≫ (CommGroupScheme.groupHom f).hom.hom =
      (normalizedComparison (LaurentSeries Ω) (Local.cameralAction α)
        (Local.characterAction P) g d).app A x

/-- To identify the morphism on a bad disc it suffices to check the
normalization diagram on geometric generic points. Invertibility there
follows from the regular open and the generic fibre of normalization. -/
def CameralPicardDiscsOfGenericStatement : Prop :=
  ∀ {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    {t : Spec (.of Ω) ⟶ Spec (.of k)} {ι : Type v} [Finite ι]
    {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base), GoodCharacteristic k β →
  ∀ {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
    {D : LineBundle X.left} (a : Parameter X (E.twistedBase D) (Over.mk t))
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H),
    letI := (Spec.preimage t).hom.toAlgebra
    let V := regularOpen X (E.twistedRegular D) a
    (V : Set (family X (Over.mk t)).left).Nonempty →
    IsAffineHom J.toGrp.X.hom → IsAffineHom H.toGrp.X.hom →
    Smooth J.toGrp.X.hom → Smooth H.toGrp.X.hom →
    IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    (∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∉ V →
      ∃ (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (d : FormalDisc X t), d.point = x.left ∧
        IsCameralDiscMapOnGenericPoints α ((CommGroupScheme.baseChange d.map).map j) ∧
        ∃ (r : LineFrame D (Over.mk d.toCurve)) (s : ρ.F.obj (op (Over.mk d.toCurve))),
          DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
            (E.baseCoords (r.restrict (discMap d (RingHom.id Ω)))
              (ρ.F.map (discMap d (RingHom.id Ω)).op s)
              (discPoint d (RingHom.id Ω) spec_id_comp a)).left ≫ pullback.fst _ _) →
    CameralPicardDiscs E a j

end Langlands.Ngo.Hitchin
