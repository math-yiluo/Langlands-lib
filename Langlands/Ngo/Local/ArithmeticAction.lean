import Langlands.Ngo.Local.CameralArithmetic
import Langlands.Ngo.Local.CameralLoopAction
import Langlands.Ngo.Local.PicardComponentNaturality
import Langlands.Ngo.Local.PicardComponentAction

/-! # Arithmetic action on geometric Picard components at a chosen lift -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v q z w r

/-- Actions through the quotient by inertia, including the criterion for a
character of either group to be invariant. -/
def ExtendsComponentAction {Γ : Type q} [Group Γ] (N : Subgroup Γ) [N.Normal] (F : Γ)
    {M : Type u} [AddCommGroup M] (τ : Representation ℤ Γ M)
    {X : Type w} {Y : Type r} [CommGroup X] [CommGroup Y]
    (d : Multiplicative M →* X) (g : X →* Y) (U : MulAut X) (V : MulAut Y) : Prop :=
  ∀ [TopologicalSpace Γ], Dense {γ₁ : Γ | ∃ (n : ℕ) (i : N), γ₁ = F ^ n * i.val} →
    (∀ n, IsLocallyConstant (fun γ₁ => τ γ₁ n)) →
    let q := QuotientGroup.mk' N
    ∃! a : ((Γ ⧸ N) →* MulAut X) × ((Γ ⧸ N) →* MulAut Y),
      (∀ γ₁ m, a.1 (q γ₁) (d (ofAdd m)) = d (ofAdd (τ γ₁ m))) ∧
      (∀ γ₁ m, a.2 (q γ₁) (g (d (ofAdd m))) = g (d (ofAdd (τ γ₁ m)))) ∧
      (∀ x, IsLocallyConstant (fun σ => a.1 σ x)) ∧
      (∀ y, IsLocallyConstant (fun σ => a.2 σ y)) ∧
      a.1 (q F) = U ∧ a.2 (q F) = V ∧
      (∀ σ x, a.2 σ (g x) = g (a.1 σ x)) ∧
      ∀ {T : Type z} [CommGroup T],
        (∀ χ : X →* T, (∀ x, χ (U x) = χ x) ↔
          ∀ γ₁ m, χ (d (ofAdd (τ γ₁ m))) = χ (d (ofAdd m))) ∧
        (∀ χ : Y →* T, (∀ y, χ (V y) = χ y) ↔
          ∀ γ₁ m, χ (g (d (ofAdd (τ γ₁ m)))) = χ (g (d (ofAdd m))))

set_option maxHeartbeats 1800000 in
/-- Transport of every compatible geometric component presentation along
Weyl relabellings and arithmetic lifts acting on the geometric closure. -/
def HasPicardTransport {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (π : Inertia K →* D.datum.weylGroup)
    [FiniteDimensional (LaurentSeries K) (monodromyField π)]
    [IsGalois (LaurentSeries K) (monodromyField π)]
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] monodromyField π)
    (ht : TwistedTorsorStatement.{u}) (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (l : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* FixedWeil.points ρ (characterAction D.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))) : Prop :=
  letI : Algebra (PowerSeries K) (monodromyField π) := inferInstance
  letI : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
  let L := monodromyField π
  let θ := branchGalois π
  ∀ (J : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj J.X] [Smooth J.X.hom] [IsAffineHom J.X.hom] (i : J ⟶ G),
    Function.Bijective (targetLoop i) →
    ∀ (P : IndSchemePresentation (grassmannian J)) (Q' : IndSchemePresentation (grassmannian G)),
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
    ∀ (f : Pts →* M) (j : CentreTorsionEquiv D π K) (e : X ≃* M),
    IsCameralPair D θ π ρ y f j →
    let c := centreToCoinvariants D π j
    let a := (Coinvariants.mk (cocharacterRep D π)).toAddMonoidHom.toMultiplicative
    let d := e.symm.toMonoidHom.comp a
    let w₀ := l.comp (targetLoop i)
    (∀ x, e (u₀ x) = f (w₀ x)) → Function.MulExact (e.symm.toMonoidHom.comp c) g →
    (∀ (b : C →ₐ[PowerSeries K] integralClosure (PowerSeries K) L)
      (s : letI := discResidue K; integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
      CameralRelabelling D θ π ρ y b s →
      ∀ (w : D.datum.weylGroup) (π' : Inertia K →* D.datum.weylGroup),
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
    ∀ (Γ : Type q) [Group Γ] (N : Subgroup Γ) [N.Normal] (iN : Inertia K ≃* N)
      (σ : Γ →* RingAut (GeometricClosure K)) (α : Γ →* D.datum.Aut),
      (∀ i z, σ (iN i).val z = i z) → (∀ i, α (iN i).val = (π i).val) →
      ∀ (F : Γ) (k : K →+* K), TameBaseCompatible k (σ F).toRingHom →
      let b := ((α F)⁻¹).weightMap
      let ev := weilGenericEval ρ (characterAction D.datum) y
      ∃ (φ : Γ →* RingAut L) (τ : Representation ℤ Γ D.Y)
        (R : (loop J).obj A ≃* (loop J).obj A) (U : X ≃* X) (V : Y ≃* Y)
        (Z : (D.X ⧸ Q D) →+ (D.X ⧸ Q D)),
        (∀ γ₁ z, (φ γ₁ z).val = σ γ₁ z.val) ∧
        (∀ γ₁ n, τ γ₁ n = ((α γ₁)⁻¹).coweightMap n) ∧
        (∀ [TopologicalSpace Γ], IsLocallyConstant ⇑α → ∀ n, IsLocallyConstant (fun γ₁ => τ γ₁ n)) ∧
        (∀ x, ev (w₀ (R x)) = (Units.map (φ F).toRingHom.toMonoidHom).comp
          ((ev (w₀ x)).comp b.toAddMonoidHom.toMultiplicative)) ∧
        (∀ x, U (u₀ x) = u₀ (R x)) ∧ (∀ x, V (g x) = g (U x)) ∧
        (∀ x, Z ((Q D).mkQ x) = (Q D).mkQ (b x)) ∧
        (∀ z, U (e.symm (c z)) = e.symm (c (mapDiagonalComponents k Z z))) ∧
        (∀ F', F⁻¹ * F' ∈ N → ∀ n,
          U (d (ofAdd n)) = d (ofAdd (τ F' n)) ∧
          V (g (d (ofAdd n))) = g (d (ofAdd (τ F' n)))) ∧
        ExtendsComponentAction.{u,q,z,_,_} N F τ d g U V ∧
        ∀ (r₀ : H →* H) (s₀ : B →* B) (hr : Continuous r₀) (hs : Continuous s₀),
          (∀ x, r₀ (picardLoop ht J A x) = picardLoop ht J A (R x)) →
          (∀ h, s₀ (p h) = p (r₀ h)) →
          componentMap r₀ hr = U.toMonoidHom ∧ componentMap s₀ hs = V.toMonoidHom

set_option maxHeartbeats 1500000 in
/-- Descent from the geometric closure and a full generic orbit supply the
transport property for every bijective loop comparison. -/
def ArithmeticActionStatement : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (π : Inertia K →* D.datum.weylGroup)
    [FiniteDimensional (LaurentSeries K) (monodromyField π)]
    [IsGalois (LaurentSeries K) (monodromyField π)]
    {C : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] monodromyField π),
    let θ := branchGalois π
    Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C) = Nat.card D.datum.weylGroup →
    Function.Injective (fun w => y.comp (genericAction (LaurentSeries K) ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (y a) = y (genericAction (LaurentSeries K) ρ (π i) a)) →
    CameralFrobenius.{u,v,_,_,q} D θ π ρ y →
    ∀ (ht : TwistedTorsorStatement.{u}) (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
      [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom]
      (l : (loop G).obj (CommAlgCat.of (CommRingCat.of K) K) →* FixedWeil.points ρ (characterAction D.datum)
        (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))),
    Function.Bijective l → HasPicardTransport.{u,v,q,z} D π ρ y ht G l

end Langlands.Ngo.Local
