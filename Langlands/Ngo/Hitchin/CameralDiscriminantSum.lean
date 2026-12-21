import Langlands.Ngo.Hitchin.CameralWeightFibre
import Langlands.Ngo.DeltaCodimension.FramedCover
import Langlands.Ngo.Hitchin.LineTwistProperty
import Langlands.Ngo.Local.CameralRank

/-! # The discriminant and conductor sum on the twisted Hitchin base -/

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

section Arc
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} {ι : Type v} [Finite ι]
  {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N}
  {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
  {B : ToralTwist X.hom ρ act} {δ : ToralDilation k P} (E : B.Dilation δ)
  {D : LineBundle X.left}

/-- In line and outer frames, the toral arc is the restriction of the given
section to a formal coordinate disc centred at the specified geometric point. -/
def IsSectionArc (a : Parameter X (E.twistedBase D) (Over.mk t))
    (x : Over.mk t ⟶ X) (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) : Prop :=
  letI := (Spec.preimage t).hom.toAlgebra
  ∃ (d : FormalDisc X t), d.point = x.left ∧
    ∃ (r : LineFrame D (Over.mk d.toCurve)) (s : ρ.F.obj (op (Over.mk d.toCurve))),
      DiscCover.discMap α ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
        (E.baseCoords (r.restrict (discMap d (RingHom.id Ω)))
          (ρ.F.map (discMap d (RingHom.id Ω)).op s)
          (discPoint d (RingHom.id Ω) spec_id_comp a)).left ≫ pullback.fst _ _

/-- The local correction is the inertia codimension for every lift and
the toric rank drop for every realization of the normalized local model. -/
def IsArcConductor (α : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω) (c : ℕ) : Prop :=
  (∃ y, Local.IsCameralLift α y) ∧
  (∀ y, Local.IsCameralLift α y → ∃ h : Local.HasFreeOrbit (LaurentSeries Ω) (toralAction Ω P) y,
    Local.cameralConductor P y h = c) ∧
  ∀ (H : CommGroupScheme (Spec (.of (PowerSeries Ω)))) [IsAffine H.toGrp.X.left],
    (affinePointFunctor H.toGrp ≅ FixedWeil.pointFunctor (Local.normalizedAction α)
      (Local.characterAction P)) →
    splitRank (Local.specialFibre H.toGrp) + ↑c = ↑(Module.finrank ℤ M)
end Arc

/-- Ngô, Proposition 4.9.5, local sum for the normalization expression of
Corollary 4.9.4. The sum includes every point outside the regular open. -/
def CameralDiscriminantSumStatement : Prop :=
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
      let I := (Over.mk (b ≫ U.hom) ⟶ X)
      (∀ x : I, ∃ α, IsSectionArc E p x α) ∧
      ∃ S : Finset I,
        (∀ x : I, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ regularOpen X rs p) ∧
        ∀ α : I → (toralInvariants Ω P →ₐ[Ω] PowerSeries Ω), (∀ x, IsSectionArc E p x (α x)) →
          (∀ x, α x (rootDiscriminant Ω P) ≠ 0) ∧
          (∀ x, x ∈ S ↔ 0 < Local.discriminantOrder (α x)) ∧
          ∃ (_ : ∀ x, Module.Finite (PowerSeries Ω) (Local.cameralAlgebra (α x))) (c : I → ℕ),
            (∀ x, IsArcConductor (α x) (c x) ∧
              2 * Local.lieDefectDimension (α x) + c x = Local.discriminantOrder (α x)) ∧
            Δ Ω b = ∑ x ∈ S, Local.lieDefectDimension (α x) ∧
            2 * Δ Ω b = ∑ x ∈ S, (Local.discriminantOrder (α x) - c x) ∧
            2 * Δ Ω b + ∑ x ∈ S, c x = ∑ x ∈ S, Local.discriminantOrder (α x)

end Langlands.Ngo.Hitchin
