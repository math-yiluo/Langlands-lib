import Langlands.Ngo.Hitchin.CameralPicardDefect
import Langlands.Ngo.Hitchin.LineFrameDegree

/-! # Common formal discs for the conductor and the Picard stack kernel -/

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

/-- The local kernel factors on the singular support and the conductor sum use
one family of section arcs. With the product comparison, the very same factors
present the stack kernel, with its dimension given by the cameral defect. -/
def CameralPicardSupportStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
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
      let I := (Over.mk t ⟶ X)
      letI := (Spec.preimage t).hom.toAlgebra
      ∀ {J H' : CommGroupScheme Y.left} (j : J ⟶ H'), CameralPicardDiscs E p j →
      ∃ (S : Finset I) (ξ : I → (toralInvariants Ω P →ₐ[Ω] PowerSeries Ω))
        (_ : ∀ x, Module.Finite (PowerSeries Ω) (Local.cameralAlgebra (ξ x)))
        (d : I → FormalDisc X t) (c : I → ℕ) (Q : S → GroupScheme (Spec (.of Ω))),
        (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ regularOpen X rs p) ∧
        (∀ x, x ∈ S ↔ 0 < Local.discriminantOrder (ξ x)) ∧
        (∀ x, (d x).point = x.left ∧
          (∃ (r : LineFrame D (Over.mk (d x).toCurve)) (s' : ρ.F.obj (op (Over.mk (d x).toCurve))),
            DiscCover.discMap (ξ x) ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
              (E.baseCoords (r.restrict (discMap (d x) (RingHom.id Ω)))
                (ρ.F.map (discMap (d x) (RingHom.id Ω)).op s')
                (discPoint (d x) (RingHom.id Ω) spec_id_comp p)).left ≫ pullback.fst _ _) ∧
          IsCameralDisc σ (E.twistedCover D) F ((d x).map ≫ p.left) (ξ x) ∧
          ξ x (rootDiscriminant Ω P) ≠ 0 ∧ IsArcConductor (ξ x) (c x) ∧
          2 * Local.lieDefectDimension (ξ x) + c x = Local.discriminantOrder (ξ x)) ∧
        (∀ x : S, let f := (CommGroupScheme.baseChange (d x).map).map j
          IsCameralDiscMap (ξ x) f ∧ IsPicardDiscKernel f (Q x) ∧
          topologicalKrullDim (Q x).X.left = (Local.lieDefectDimension (ξ x) : WithBot ℕ∞)) ∧
        Δ Ω b = ∑ x ∈ S, Local.lieDefectDimension (ξ x) ∧
        2 * Δ Ω b = ∑ x ∈ S, (Local.discriminantOrder (ξ x) - c x) ∧
        2 * Δ Ω b + ∑ x ∈ S, c x = ∑ x ∈ S, Local.discriminantOrder (ξ x) ∧
        (LineFrameDegreeStatement.{u} →
          2 * (Δ Ω b : ℤ) = Nat.card ι * Curve.degree X D - ∑ x ∈ S, (c x : ℤ)) ∧
        (HasPicardDiscProduct X t j →
          ∃ G : PicardKernelRepresentation Y j, Nonempty (G.group.toGrp ≅ GroupScheme.pi Q) ∧
            Smooth G.group.X.hom ∧ topologicalKrullDim G.group.X.left = (Δ Ω b : WithBot ℕ∞))

end Langlands.Ngo.Hitchin
