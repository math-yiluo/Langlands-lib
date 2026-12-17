import Langlands.Ngo.Local.CameralNaturality
import Langlands.Ngo.Local.PicardComponentTransport

/-! # The chosen point and the arithmetic action on geometric components -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v r t q

/-- Change of cameral point and action of a Frobenius lift on the geometric
component sequence, computed on loops and on cocharacter classes. -/
def PicardComponentNaturalityStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L] [IsAlgClosed K]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type v} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (ht : TwistedTorsorStatement.{v})
    (J G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj J.X] [IsCommMonObj G.X] [Smooth J.X.hom] [Smooth G.X.hom]
    [IsAffineHom J.X.hom] [IsAffineHom G.X.hom] (i : J ⟶ G)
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
    let Pts := FixedWeil.points ρ (characterAction D.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))
    let M := Multiplicative (cocharacterRep D π).Coinvariants
    Function.Surjective g →
    ∀ (l : (loop G).obj A →* Pts) (f : Pts →* M) (j : CentreTorsionEquiv D π K) (e : X ≃* M),
    IsCameralPair D θ π ρ y f j →
    let c := centreToCoinvariants D π j
    let a := (Coinvariants.mk (cocharacterRep D π)).toAddMonoidHom.toMultiplicative
    let d := e.symm.toMonoidHom.comp a
    let w₀ := l.comp (targetLoop i)
    (∀ x, e (u₀ x) = f (w₀ x)) → Function.MulExact (e.symm.toMonoidHom.comp c) g →
    (∀ (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L)
      (s : letI := discResidue K; integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
      CameralRelabelling D θ π ρ y b s →
      ∀ (w : D.datum.weylGroup) (π' : I →* D.datum.weylGroup),
      (∀ h, π' h = w⁻¹ * π h * w) →
      let y' := y.comp (genericAction (LaurentSeries K) ρ w)
      ∀ f' j', IsCameralPair D θ π' ρ y' f' j' →
      let c' := centreToCoinvariants D π' j'
      let a' := (Coinvariants.mk (cocharacterRep D π')).toAddMonoidHom.toMultiplicative
      ∃! e' : X ≃* Multiplicative (cocharacterRep D π').Coinvariants,
        (∀ x, e' (u₀ x) = f' (w₀ x)) ∧
        (∀ n, e'.symm (a' (ofAdd (w.val.coweightMap n))) = d (ofAdd n)) ∧
        (∀ n, g (e'.symm (a' (ofAdd (w.val.coweightMap n)))) = g (d (ofAdd n))) ∧
        (∀ z, e'.symm (c' z) = e.symm (c z)) ∧
        Function.MulExact (e'.symm.toMonoidHom.comp c') g) ∧
    (CameralFrobenius.{v,u,r,t,q} D θ π ρ y →
      ∀ (Γ : Type q) [Group Γ] (N : Subgroup Γ) [N.Normal] (iN : I ≃* N)
        (F : Γ) (τ : Representation ℤ Γ D.Y),
      (∀ h m, τ (iN h).val m = cocharacterRep D π h m) →
      ∀ (k : K →+* K) (φ : L →+* L), TameBaseCompatible k φ →
      ∀ (b : D.X →ₗ[ℤ] D.X),
      (∀ h', ∃ h, (∀ z, φ (θ h z) = θ h' (φ z)) ∧
        ∀ x, b (characterRep D π h' x) = characterRep D π h (b x)) →
      (∀ n x, D.datum.toLinearMap x (τ F n) = D.datum.toLinearMap (b x) n) →
      Q D ≤ (Q D).comap b →
      ∀ (S : Pts → Pts) (R : (loop J).obj A → (loop J).obj A),
      (∀ t, weilGenericEval ρ (characterAction D.datum) y (S t) =
        (Units.map φ.toMonoidHom).comp ((weilGenericEval ρ (characterAction D.datum) y t).comp
          b.toAddMonoidHom.toMultiplicative)) →
      (∀ x, w₀ (R x) = S (w₀ x)) →
      ∃ (U : X ≃* X) (V : Y ≃* Y) (Z : (D.X ⧸ Q D) →+ (D.X ⧸ Q D)),
        (∀ x, U (u₀ x) = u₀ (R x)) ∧ (∀ x, V (g x) = g (U x)) ∧
        (∀ x, Z ((Q D).mkQ x) = (Q D).mkQ (b x)) ∧
        (∀ z, U (e.symm (c z)) = e.symm (c (mapDiagonalComponents k Z z))) ∧
        (∀ F', F⁻¹ * F' ∈ N → ∀ n,
          U (d (ofAdd n)) = d (ofAdd (τ F' n)) ∧
          V (g (d (ofAdd n))) = g (d (ofAdd (τ F' n)))) ∧
        ∀ (r₀ : H →* H) (s₀ : B →* B) (hr : Continuous r₀) (hs : Continuous s₀),
          (∀ x, r₀ (picardLoop ht J A x) = picardLoop ht J A (R x)) →
          (∀ h, s₀ (p h) = p (r₀ h)) →
          componentMap r₀ hr = U.toMonoidHom ∧ componentMap s₀ hs = V.toMonoidHom)

end Langlands.Ngo.Local
