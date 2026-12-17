import Langlands.Ngo.Local.CentreEquivariance
import Langlands.GroupScheme.Loop.NeutralCosets
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Langlands.Topology.ComponentGroup

/-! # Transport of the geometric Picard components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Multiplicative Representation

universe u v t

/-- Transport a map of neutral loops to both actual Picard component groups,
using the formula for the valuation and its compatibility with the centre. -/
def PicardComponentTransportStatement : Prop :=
  ∀ {K : Type v} [Field K] [IsAlgClosed K] (ht : TwistedTorsorStatement.{v})
    (J G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj J.X] [IsCommMonObj G.X] [Smooth J.X.hom] [Smooth G.X.hom]
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom]
    (P : IndSchemePresentation (grassmannian J)) (Q' : IndSchemePresentation (grassmannian G)),
    let A := CommAlgCat.of (CommRingCat.of K) K
    let H := (Picard.functorOfTwists ht J).obj A
    let B := (Picard.functorOfTwists ht G).obj A
    letI : TopologicalSpace H := P.geometricTopology
    letI : TopologicalSpace B := Q'.geometricTopology
    ∀ [SeparatelyContinuousMul H] [SeparatelyContinuousMul B] (p : H →* B) (hp : Continuous p),
    let g := componentMap p hp
    let X := ComponentGroup H
    let Y := ComponentGroup B
    let u₀ := (componentProjection H).comp (picardLoop ht J A)
    Function.Surjective g →
    ∀ (D : BasedDatum.{u,v,v}) {I : Type t} [Group I] (π π' : I →* D.datum.weylGroup)
      (j : CentreTorsionEquiv D π K) (j' : CentreTorsionEquiv D π' K),
    let M := Multiplicative (cocharacterRep D π).Coinvariants
    let M' := Multiplicative (cocharacterRep D π').Coinvariants
    let c := centreToCoinvariants D π j
    let c' := centreToCoinvariants D π' j'
    let T := DiagonalComponents K (D.X ⧸ Q D)
    let a := (Coinvariants.mk (cocharacterRep D π)).toAddMonoidHom.toMultiplicative
    let a' := (Coinvariants.mk (cocharacterRep D π')).toAddMonoidHom.toMultiplicative
    ∀ (e : X ≃* M) (e' : X ≃* M'),
    Function.MulExact (e.symm.toMonoidHom.comp c) g →
    Function.MulExact (e'.symm.toMonoidHom.comp c') g →
    ∀ (v₀ : (loop J).obj A → M) (v₁ : (loop J).obj A → M'),
    (∀ x, e (u₀ x) = v₀ x) → (∀ x, e' (u₀ x) = v₁ x) →
    ∀ (S : (loop J).obj A → (loop J).obj A) (m : M →* M') (Z : T → T),
    (∀ x, v₁ (S x) = m (v₀ x)) → (∀ z, c' (Z z) = m (c z)) →
    ∃ (U : X →* X) (V : Y →* Y),
      (∀ x, U (u₀ x) = u₀ (S x)) ∧ (∀ y, V (g y) = g (U y)) ∧
      (∀ y, e' (U y) = m (e y)) ∧
      (∀ z, U (e.symm (c z)) = e'.symm (c' (Z z))) ∧
      (∀ (d : D.Y →+ D.Y), (∀ y, a' (ofAdd (d y)) = m (a (ofAdd y))) →
        ∀ y, V (g (e.symm (a (ofAdd y)))) = g (e'.symm (a' (ofAdd (d y))))) ∧
      (Function.Bijective m → Function.Surjective Z → Function.Bijective U ∧ Function.Bijective V) ∧
      (∀ (U' : X →* X) (V' : Y →* Y), (∀ x, U' (u₀ x) = u₀ (S x)) →
        (∀ y, V' (g y) = g (U' y)) → U' = U ∧ V' = V) ∧
      ∀ (r : H →* H) (s : B →* B) (hr : Continuous r) (hs : Continuous s),
        (∀ x, r (picardLoop ht J A x) = picardLoop ht J A (S x)) →
        (∀ h, s (p h) = p (r h)) → componentMap r hr = U ∧ componentMap s hs = V

end Langlands.Ngo.Local
