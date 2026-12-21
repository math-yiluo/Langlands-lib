import Langlands.Endoscopy.Weighted.UnramifiedUnitLang
import Langlands.Endoscopy.TwistedSpaceChart
import Mathlib.RepresentationTheory.Basic

/-! # The compact torus argument at a ramified datum in MW VII.2.1 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison LocalGalois.Separable

universe u v w z s t l

/-- The rational points of the image of an integral subgroup under a quotient
homomorphism. In VII.2.1 the image is the integral torus for the Levi. -/
def fixedIntegralImage (Γ : Type*) [Group Γ] {U Q : Type*} [Group U] [Group Q]
    [MulDistribMulAction Γ Q] (J : Subgroup U) (p : U →* Q) : Subgroup Q :=
  J.map p ⊓ FixedPoints.subgroup Γ Q

/-- The compact argument on a twisted space. The map `q` from the integral
torus has image `J`, the integral points over the maximal unramified extension
of the ambient torus modulo the fixed centre. The point `e` induces `θ` on
the torus and `basePoint` is its translate by `a`. -/
def RamifiedUnitCancellation {Γ : Type u} [Group Γ] {U : Type v} [Group U]
    [MulDistribMulAction Γ U] {Q : Type w} [Group Q] [MulDistribMulAction Γ Q]
    (J : Subgroup U) (p : U →* Q) : Prop :=
  ∀ {T : Type z} [CommGroup T] [MulDistribMulAction Γ T]
    (q : T →* U) (_hq : q.range = J) (_eq : ∀ (σ : Γ) y, q (σ • y) = σ • q y)
    (θ : MulAut T) (_hθ : ∀ (σ : Γ) y, θ (σ • y) = σ • θ y)
    (_hz : ∀ y ∈ q.ker, θ y = y)
    {G : Type s} [Group G] {X : Type t} (B : TwistedSpace G X) (K : Subgroup G)
    (j : T →* G) (e : X) (_he : ∀ y, B.ad e (j y) = j (θ y))
    (_hK : ∀ y, (∀ σ : Γ, σ • y = y) → j y ∈ K)
    (_hn : ∀ y, (∀ σ : Γ, σ • q y = q y) → j y ∈ Subgroup.normalizer K)
    (a : T),
    let basePoint := B.left (j a) e
    let C := B.chart basePoint '' (K : Set G)
    let D := fixedIntegralImage Γ J p
    (∀ y, (∀ σ : Γ, σ • q y = q y) → B.conj (j y)⁻¹ '' C = C) ∧
    ∀ {E : Type l} [AddCommGroup E] [Module ℂ E] (π : Representation ℂ D E)
      (χ : D →* ℂˣ) (d : E) (r : Set X → E →ₗ[ℂ] ℂ),
      χ ≠ 1 → (∀ x, (χ x : ℂ) • π x d = d) →
      (∀ (x : D) (y : T), (∀ σ : Γ, σ • q y = q y) → p (q y) = x.val →
        r (B.conj (j y)⁻¹ '' C) (π x d) = r C d) →
      r C d = 0

/-- Lifting on compact torus quotients and the resulting cancellation in
MW VII.2.1(ii), p. 777. The models represent the ambient quotient torus
and the connected kernel of its map to the Levi quotient torus. -/
def SplittingRamifiedUnitStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G H : GroupScheme (Spec (CommRingCat.of F))),
    IsConnectedReductive G → IsConnectedReductive H →
    ∀ (M : IntegralModel ↥𝒪[F] F G) (N : IntegralModel ↥𝒪[F] F H),
    IsReductive M.group → IsReductive N.group →
    let Γ := SeparableClosure F ≃ₐ[F] SeparableClosure F
    let A := CommAlgCat.of F (SeparableClosure F)
    ∀ {Q : Type v} [Group Q] [MulDistribMulAction Γ Q]
      (p : G.affinePoints A →* Q) (i : H.affinePoints A →* G.affinePoints A),
      Function.Injective i →
      (∀ (σ : Γ) y, i (σ • y) = σ • i y) →
      (∀ (σ : Γ) y, p (σ • y) = σ • p y) →
      (unramifiedUnit N).map i = unramifiedUnit M ⊓ p.ker →
      (∀ x : fixedIntegralImage Γ (unramifiedUnit M) p,
        ∃ y ∈ unramifiedUnit M, p y = x.val ∧ ∀ σ : Γ, σ • y = y) ∧
      RamifiedUnitCancellation.{u, u, v, z, s, t, l} (Γ := Γ) (unramifiedUnit M) p

end Langlands.Stabilization.Descent
