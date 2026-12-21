import Langlands.Ngo.Hitchin.CameralDiscriminantSum
import Langlands.Ngo.Hitchin.PicardKernel
import Langlands.Ngo.Local.CameralPicard
import Langlands.GroupScheme.Products

/-! # Picard kernels on the discriminant support of a geometric section -/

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

open Langlands.GroupScheme.Loop Langlands.GroupScheme.IntegralModel
open Langlands.GroupScheme.FppfTorsor

section Disc
variable {Ω : Type u} [Field Ω]
  {G H : CommGroupScheme (Spec (.of (PowerSeries Ω)))}

/-- A smooth affine commutative kernel for extension of framed torsors along `f`.
The presentation tests every algebra over the residue field. -/
def IsPicardDiscKernel (f : G ⟶ H) (Q : GroupScheme (Spec (.of Ω))) : Prop :=
  ∃ (_ : IsAffineHom G.toGrp.X.hom) (_ : IsAffineHom H.toGrp.X.hom)
    (_ : Smooth G.toGrp.X.hom) (_ : Smooth H.toGrp.X.hom),
    IsCommMonObj Q.X ∧ IsAffineHom Q.X.hom ∧ Smooth Q.X.hom ∧
    Nonempty (KernelPresentation (picardLaw (k := .of Ω) G.toGrp)
      (mapGroupOfTwists (k := .of Ω) twistedTorsorStatement (CommGroupScheme.groupHom f)) Q)

/-- Compatibility of the actual change of group on a completed disc with the
map on fixed Weil groups induced by normalization. -/
def IsCameralDiscMap {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
    (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (f : G ⟶ H) : Prop :=
  ∃ (_ : IsAffine G.toGrp.X.left) (_ : IsAffine H.toGrp.X.left)
    (_ : Smooth G.toGrp.X.hom) (_ : Smooth H.toGrp.X.hom)
    (_ : Module.Finite (PowerSeries Ω) (Local.cameralAlgebra α))
    (g : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (Local.cameralAction α)
      (Local.characterAction P))
    (d : affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (Local.normalizedAction α)
      (Local.characterAction P)),
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries Ω) (LaurentSeries Ω)) g) ∧
    FixedWeil.TangentComparison g ∧
    CommGroupScheme.groupHom f = AffinePointComparison.map
      (normalizedComparison (LaurentSeries Ω) (Local.cameralAction α) (Local.characterAction P) g d)
end Disc

section Curve
variable {k Ω : Type u} [Field k] [Field Ω]

/-- The product comparison in Ngô §§4.8.2 and 4.9.1, expressed on the given
stack kernel and its local factors. No dimension appears in this input. -/
def HasPicardDiscProduct (X : Over (Spec (.of k))) (t : Spec (.of Ω) ⟶ Spec (.of k))
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H) : Prop :=
  IsAffineHom J.toGrp.X.hom → IsAffineHom H.toGrp.X.hom →
  Smooth J.toGrp.X.hom → Smooth H.toGrp.X.hom →
  ∀ (V : (family X (Over.mk t)).left.Opens), IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    ∀ (S : Finset (Over.mk t ⟶ X)), (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) →
    ∀ Q : S → GroupScheme (Spec (.of Ω)),
      (∀ x : S, ∃ d : FormalDisc X t, d.point = x.val.left ∧
        IsPicardDiscKernel ((CommGroupScheme.baseChange d.map).map j) (Q x)) →
      ∃ R : PicardKernelRepresentation (Over.mk (projection X (Over.mk t))) j,
        Nonempty (R.group.toGrp ≅ GroupScheme.pi Q)

variable {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {ι : Type v} [Finite ι]
  {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
  {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
  {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  {D : LineBundle X.left}

/-- Good reduction off the discriminant and the normalized comparison at each
remaining point, using the same disc for the section and the group schemes. -/
def CameralPicardDiscs (a : Parameter X (E.twistedBase D) (Over.mk t))
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H) : Prop :=
  letI := (Spec.preimage t).hom.toAlgebra
  let V := regularOpen X (E.twistedRegular D) a
  IsAffineHom J.toGrp.X.hom ∧ IsAffineHom H.toGrp.X.hom ∧
  Smooth J.toGrp.X.hom ∧ Smooth H.toGrp.X.hom ∧
  IsIso ((CommGroupScheme.baseChange V.ι).map j) ∧
  ∀ x : Over.mk t ⟶ X, mark X x (IsLocalRing.closedPoint Ω) ∉ V →
    ∃ (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (d : FormalDisc X t), d.point = x.left ∧
      IsCameralDiscMap α ((CommGroupScheme.baseChange d.map).map j) ∧
      ∃ (r : LineFrame D (Over.mk d.toCurve)) (s : ρ.F.obj (op (Over.mk d.toCurve))),
        DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
          (E.baseCoords (r.restrict (discMap d (RingHom.id Ω)))
            (ρ.F.map (discMap d (RingHom.id Ω)).op s)
            (discPoint d (RingHom.id Ω) spec_id_comp a)).left ≫ pullback.fst _ _
end Curve

/-- The normalization formula for the stack kernel, conditional on compatibility
on the discs and the geometric product comparison. -/
def CameralPicardDefectStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [GeometricallyConnected X.hom]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base), GoodCharacteristic k β →
  ∀ {Θ : Type w} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    (B : ToralTwist X.hom ρ act) {δ : ToralDilation k P} (E : B.Dilation δ)
    (H : B.Weyl) (R : Over X.left) [IsFinite R.hom] [Etale R.hom]
    (s : ρ.F.obj (op R)) (F : DeckSections R H.group (weylAction act)),
    (∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s) →
    (∀ θ : Θ, ρ.F.map (F.deck θ).asIso.hom.op s =
      ρ.act s (LocallyConstant.const R.left θ⁻¹)) →
    (∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w)) →
  ∀ (D : LineBundle X.left) (A : Over (Spec (.of k))) (a : Parameter X (E.twistedBase D) A)
    (σ : SchemeAction H.group (E.twistedSpace D)) (hπ : σ.IsInvariant (E.twistedCover D)),
    (∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x)) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let rs := E.twistedRegular D
    let U := regularBase X rs a
    let Δ := cameralDelta X rs a σ (E.twistedCover D) hπ R F (deckCharacterAction act)
    ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      let p := FramedFibre.special rs a b
      let t := b ≫ U.hom
      let Y := Over.mk (projection X (Over.mk t))
      ∀ {J H' : CommGroupScheme Y.left} (j : J ⟶ H'),
        CameralPicardDiscs E p j → HasPicardDiscProduct X t j → HasGlobalDefect Y j (Δ Ω b)

end Langlands.Ngo.Hitchin
