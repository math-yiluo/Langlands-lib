import Langlands.Stabilization.Local.Archimedean.RealEndoscopicBounds
import Langlands.Stabilization.Local.Weighted.LeviRegrouping

/-! # Composition of endoscopic theta maps over a real K-space (MW IX.7.2) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean
open Weighted

universe u v w r k l p t x a b h z j

variable {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
  {Z : Type t} [AddCommGroup Z] [Module ℂ Z] {L : Type a}

/-- One first compact map. At each projected Levi datum `S` is stable rational
 theta and `η` is stable compact rational theta on the transferred input. -/
structure RealThetaFibres (F : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z)
    (V : L → Type h) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] where
  U : L → Type b
  [finite : ∀ i, Fintype (U i)]
  D : LeviProjection L F.F.Param U
  m : ℕ
  ne : ∀ i s, D.leviElliptic i s → D.leviIndex i s ≠ 0
  coeff : ∀ s, F.F.coeff s = endoscopicFactor (D.ambientElliptic s) m (D.ambientIndex s)
  Y : ∀ i, U i → Type z
  [add : ∀ i s, AddCommGroup (Y i s)]
  [moduleY : ∀ i s, Module ℂ (Y i s)]
  tr : ∀ i s, V i →ₗ[ℂ] Y i s
  S : ∀ i s, Y i s →ₗ[ℂ] Z
  η : ∀ i s, F.F.Param → C.Q →ₗ[ℂ] Y i s

attribute [instance] RealThetaFibres.finite RealThetaFibres.add RealThetaFibres.moduleY

namespace RealThetaFibres
variable {F : RealFirst.{u,v,w,r,k,l,p,t,x} C W Z}
  {V : L → Type h} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (P : RealThetaFibres.{u,v,w,r,k,l,p,t,x,a,b,h,z} F V)

/-- Compact rational theta after transfer to each elliptic Levi datum. -/
def Assembles (B : ∀ i, C.Q →ₗ[ℂ] V i) : Prop :=
  ∀ i s, P.D.leviElliptic i s → ∀ f, P.tr i s (B i f) =
    ∑ t with P.D.project i t = s,
      endoscopicFactor (P.D.ambientElliptic t) (P.D.leviIndex i s) (P.D.ambientIndex t) • P.η i s t f

/-- The rational first map on a Levi input. -/
def lower (i : L) (v : V i) := P.D.lower P.m i (fun s => P.S i s (P.tr i s v))

/-- Stable composition in the ambient endoscopic groups, indexed by split components. -/
def Expands [Fintype L] : Prop :=
  ∀ t f, F.S.stable F.base (F.F.groupAt t) (F.F.transfer t f) =
    ∑ i, if P.D.leviElliptic i (P.D.project i t) then
      P.S i (P.D.project i t) (P.η i (P.D.project i t) t f) else 0

end RealThetaFibres

/-- IX.7.2(i) by comparison of all first maps, then IX.7.4(2) by
cancellation away from the endpoints. -/
def RealThetaFibresStatement : Prop :=
  ∀ {C : Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    {J : Type j} {Z : J → Type t} [∀ e, AddCommGroup (Z e)] [∀ e, Module ℂ (Z e)]
    {L : Type a} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {V : L → Type h} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (F : ∀ e, RealFirst.{u,v,w,r,k,l,p,t,x} C W (Z e))
    (P : ∀ e, RealThetaFibres.{u,v,w,r,k,l,p,t,x,a,b,h,z} (F e) V)
    (B' : ∀ i, C.Q →ₗ[ℂ] V i), (∀ e, (P e).Assembles B') → (∀ e, (P e).Expands) →
    (∀ e f, (F e).first f = ∑ i, (P e).lower i (B' i f)) ∧
    ∀ (tr : ∀ e, V ⊥ →ₗ[ℂ] Z e) (c' : C.Q →ₗ[ℂ] V ⊥) (Q' : ∀ i, V i →ₗ[ℂ] V ⊥),
      Function.Injective (fun x => fun e => tr e x) →
      (∀ e f, tr e (c' f) = (F e).first f) →
      (∀ e i v, tr e (Q' i v) = (P e).lower i v) →
      (∀ f, c' f = ∑ i, Q' i (B' i f)) ∧
      ∀ (c : C.Q →ₗ[ℂ] V ⊥) (B : ∀ i, C.Q →ₗ[ℂ] V i) (Q : ∀ i, V i →ₗ[ℂ] V ⊥),
        (∀ f, c f = ∑ i, Q i (B i f)) → (⊥ : L) ≠ ⊤ →
        Q ⊥ = LinearMap.id → Q' ⊥ = LinearMap.id →
        (∀ i, i ≠ ⊥ → B' i = B i) → (∀ i, i ≠ ⊤ → Q' i = Q i) →
        ∀ f, c' f - c f = (B' ⊥ f - B ⊥ f) + (Q' ⊤ (B ⊤ f) - Q ⊤ (B ⊤ f))

end Langlands.Stabilization.Local.Archimedean
