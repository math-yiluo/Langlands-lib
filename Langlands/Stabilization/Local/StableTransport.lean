import Langlands.Stabilization.Local.StableTheta

/-! # Equivariance and central character quotients for stable subtraction -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k l m n p q

variable {ι : Type w} {A B : ι → Tests.{u,v}} {C D : ι → Tests.{l,m}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) (T : StableSystem.{l,m,w,n,k} C D W)

/-- The maps on ordinary classes take any lift of a transfer to a lift of the
corresponding transfer, after the natural identification of smaller groups. -/
def Intertwines (q : ∀ G, (A G).Q →ₗ[ℂ] (C G).Q) : Prop :=
  ∀ G, ∃ e : S.Proper G ≃ T.Proper G, ∀ s,
    S.coeff G s = T.coeff G (e s) ∧ ∃ h : S.child G s = T.child G (e s),
    ∀ x y, S.proj (S.child G s) y = S.transfer G s x →
      T.proj (T.child G (e s)) (h ▸ q (S.child G s) y) = T.transfer G (e s) (q G x)

/-- Equivariance of stable subtraction, with lower stability only on the
receiving side. This includes changes by height multipliers and affine characters. -/
def TransportStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {C D : ι → Tests.{l,m}}
    {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) (T : StableSystem.{l,m,w,n,k} C D W)
    {V : Type t} [AddCommGroup V] [Module ℂ V] {U : Type p} [AddCommGroup U] [Module ℂ U]
    (base : Row A V) (base' : Row C U) (p : V →ₗ[ℂ] U)
    (q : ∀ G, (A G).Q →ₗ[ℂ] (C G).Q),
    S.Intertwines T q → (∀ G s, T.Descends base' (T.child G s)) →
    (∀ G x, p (base G x) = base' G (q G x)) →
    ∀ G x, p (S.subtract base G x) = T.subtract base' G (q G x)

/-- Central projection in the source. The kernel of the character projection
is contained in the span of the translated differences of VIII.2.2. -/
def CentralRelations {Z : Type n} [Group Z] (χ : Z →* ℂˣ)
    {X : Type u} [AddCommGroup X] [Module ℂ X] {Y : Type q} [AddCommGroup Y] [Module ℂ Y]
    (P : X →ₗ[ℂ] Y) (τ : Z → Module.End ℂ X) : Prop :=
  Function.Surjective P ∧ LinearMap.ker P ≤
    ⨆ z, LinearMap.range (τ z - (χ z : ℂ) • LinearMap.id)

/-- Central projection after stable subtraction is independent of the compact
lift. Equivariance of the output projection is needed only on the image. -/
def CentralProjectionStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (base : Row A V) {Z : Type n} [Group Z] (χ : Z →* ℂˣ)
    (τ : Z → ∀ G, Module.End ℂ (A G).Q) (ρ : Z → Module.End ℂ V),
    (∀ z, S.Intertwines S (τ z)) → (∀ G s, S.Descends base (S.child G s)) →
    (∀ z G x, ρ z (base G x) = base G (τ z G x)) →
  ∀ (G : ι) {Y : Type q} [AddCommGroup Y] [Module ℂ Y]
    {U : Type p} [AddCommGroup U] [Module ℂ U]
    (P : (A G).Q →ₗ[ℂ] Y) (Q : V →ₗ[ℂ] U),
    CentralRelations χ P (fun z => τ z G) →
    (∀ z x, Q (ρ z (S.subtract base G x)) = (χ z : ℂ) • Q (S.subtract base G x)) →
    ∃! F : Y →ₗ[ℂ] U, ∀ x, F (P x) = Q (S.subtract base G x)

/-- Compatibility of the descended maps on changing auxiliary data by a
common extension. The two squares are checked on the common source. -/
def ComparisonStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (base : Row A V) (a : ∀ G, Module.End ℂ (A G).Q) (b : Module.End ℂ V),
    S.Intertwines S a → (∀ G s, S.Descends base (S.child G s)) →
    (∀ G x, b (base G x) = base G (a G x)) →
  ∀ (G : ι) {Y : Type q} [AddCommGroup Y] [Module ℂ Y] {Y' : Type l} [AddCommGroup Y'] [Module ℂ Y']
    {U : Type p} [AddCommGroup U] [Module ℂ U] {U' : Type m} [AddCommGroup U'] [Module ℂ U']
    (P : (A G).Q →ₗ[ℂ] Y) (P' : (A G).Q →ₗ[ℂ] Y') (Q : V →ₗ[ℂ] U) (Q' : V →ₗ[ℂ] U')
    (F : Y →ₗ[ℂ] U) (F' : Y' →ₗ[ℂ] U') (q : Y ≃ₗ[ℂ] Y') (p : U ≃ₗ[ℂ] U'),
    Function.Surjective P → (∀ x, P' (a G x) = q (P x)) →
    (∀ x, Q' (b (S.subtract base G x)) = p (Q (S.subtract base G x))) →
    (∀ x, F (P x) = Q (S.subtract base G x)) → (∀ x, F' (P' x) = Q' (S.subtract base G x)) →
    ∀ y, p (F y) = F' (q y)

def StableTransportStatement : Prop :=
  TransportStatement.{u,v,w,r,t,k,l,m,n,p} ∧
  CentralProjectionStatement.{u,v,w,r,t,k,n,p,q} ∧ ComparisonStatement.{u,v,w,r,t,k,l,m,p,q}

end Langlands.Stabilization.Local.StableSystem
