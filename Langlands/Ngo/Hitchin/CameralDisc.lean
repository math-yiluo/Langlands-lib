import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.Jet
import Langlands.Ngo.DeckCharacterAction
import Langlands.Ngo.Local.LieDefect
import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.Hitchin.ToralLineTwist
import Langlands.Ngo.ToralTwistWeyl
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.AlgebraicGeometry.PositiveSupport

/-! # A Weyl-equivariant model of a cameral cover on a formal disc -/

noncomputable section
universe u v w z

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

section Disc

variable {ι : Type v} {M : Type u} [AddCommGroup M] {N : Type z} [AddCommGroup N]
  {P : RootDatum ι M N} {Θ : Type w} [Group Θ] {act : Θ →* P.Aut}
  {X : Scheme.{u}} {T C R : Over X} {H : GroupScheme X}
  (σ : SchemeAction H T) (π : T ⟶ C) (F : DeckSections R H (weylAction act))
  {Ω : Type u} [Field Ω] (q : Spec (.of (PowerSeries Ω)) ⟶ C.left)
  (a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω)

/-- A frame over the disc and an equivariant cartesian square for the
coordinate algebra of the toral arc. The group acts on functions by pullback
along the inverse geometric translation. -/
def IsCameralDisc : Prop :=
  let S := Over.mk (q ≫ C.hom)
  let p := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries Ω) (Local.cameralAlgebra a)))
  let Z := Over.mk (p ≫ S.hom)
  let i : Z ⟶ S := Over.homMk p rfl
  ∃ (f : S ⟶ R) (y : Z ⟶ T), IsPullback y.left p π.left q ∧
    ∀ w : P.weylGroup,
      Spec.map (CommRingCat.ofHom (Local.cameralAction a w⁻¹).toRingHom) ≫ y.left =
        (σ.act (i ≫ f ≫ F.coord w) y).left

end Disc

open Opposite Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard

attribute [local instance] finite_weylGroup

/-- The geometric cameral defect is a sum of local weights. On every formal
disc the parameter is generically regular, and every equivariant toral model
of its cover gives the same weight by the Lie defect of the arc. -/
def CameralWeightStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Over (Spec (.of k)))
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
  ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
    2 * (Curve.genus X : ℤ) < Curve.degree X D →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let C := E.twistedBase D
    let T := E.twistedSpace D
    let π := E.twistedCover D
    let rs := E.twistedRegular D
    ∀ (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom]
      (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X C)
      (σ : SchemeAction H.group T) (hπ : σ.IsInvariant π),
      (∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ T),
        let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
        τ.chart r (σ.act w x) = H.action.act w (τ.chart r x)) →
      let U := regularBase X rs (evaluation X e)
      let Δ := cameralDelta X rs (evaluation X e) σ π hπ R F (deckCharacterAction act)
      ∃ W : GeometricWeight X U,
        (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
          ∃ S : Finset (Over.mk (b ≫ U.hom) ⟶ X),
            (∀ x, x ∈ S ↔ 0 < W Ω b x) ∧ Δ Ω b = ∑ x ∈ S, W Ω b x) ∧
        ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ Spec (.of k))
          (d : FormalDisc X t) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (φ : K →+* Ω)
          (b : Spec (.of Ω) ⟶ U.left) (hb : b ≫ U.hom = Spec.map (CommRingCat.ofHom φ) ≫ t)
          (x : Over.mk (b ≫ U.hom) ⟶ X),
          Spec.map (CommRingCat.ofHom φ) ≫ d.point = x.left →
          let aₓ := pointSection e (b ≫ (regularInclusion X rs (evaluation X e)).left)
            (by simpa using hb : (b ≫ (regularInclusion X rs (evaluation X e)).left) ≫ A.hom =
              Spec.map (CommRingCat.ofHom φ) ≫ t)
          let q := d.extend φ rfl ≫ aₓ.left
          q ⁻¹ᵁ rs ≠ ⊥ ∧
            ∀ a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω, a (rootDiscriminant Ω P) ≠ 0 →
              IsCameralDisc σ π F q a →
              ∀ [Module.Finite (PowerSeries Ω) (Local.cameralAlgebra a)],
                W Ω b x = Local.lieDefectDimension a

end Langlands.Ngo.Hitchin
