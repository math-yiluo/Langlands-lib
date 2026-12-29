import Langlands.Stabilization.Local.Archimedean.RealGeometricComparison
import Langlands.Stabilization.Local.Archimedean.RealEndoscopicBounds

/-! # First maps for a quasisplit inner space (MW IX.7.1, IX.7.2 and IX.7.5) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Archimedean
open Weighted CompactSystem

universe w r k l p z x b y a v h

variable {L : Type a} {T : Type l} {V : L → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] {H : Type h} [AddCommGroup H] [Module ℂ H]
  {C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {Z : Type z} [AddCommGroup Z] [Module ℂ Z]

/-- Projected data for one input. Above the fixed Levi the inner stable map `η`
is compact theta or compact rational theta, and `S` is a stable orbital row or
stable rational theta respectively. Fields at the fixed Levi are unused. -/
structure RealProperFibres (c : T → ℂ) (V : L → Type v) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (H : Type h) [AddCommGroup H] [Module ℂ H] where
  U : L → Type b
  [finite : ∀ i, Fintype (U i)]
  D : LeviProjection L T U
  n : ℕ
  ne : ∀ i s, D.leviElliptic i s → D.leviIndex i s ≠ 0
  coeff : ∀ t, c t = endoscopicFactor (D.ambientElliptic t) n (D.ambientIndex t)
  Y : ∀ i, U i → Type y
  [add : ∀ i s, AddCommGroup (Y i s)]
  [modY : ∀ i s, Module ℂ (Y i s)]
  tr : ∀ i s, V i →ₗ[ℂ] Y i s
  S : ∀ i s, Y i s →ₗ[ℂ] H
  η : ∀ i s, T → Y i s

attribute [instance] RealProperFibres.finite RealProperFibres.add RealProperFibres.modY

namespace RealProperFibres
variable {c : T → ℂ} (X : RealProperFibres.{l,b,y,a,v,h} c V H)

def lower (i : L) (u : V i) := X.D.lower X.n i (fun s => X.S i s (X.tr i s u))

/-- Expand each stable summand, identifying the bottom term separately.
Transfer compatibility of the intermediate compact maps is imposed only above `m`. -/
def Expands [Fintype L] [Fintype T] (m : L) (x : T → H)
    (F : RealFirst.{0,0,w,r,k,l,p,z,x} C W Z) (d : Z →ₗ[ℂ] H) (f : C.Q) (u : ∀ i, V i) : Prop :=
  (∃ e : T ≃ F.F.Param, (∀ t, c t = F.F.coeff (e t)) ∧
    ∀ t, x t = d (F.S.stable F.base (F.F.groupAt (e t)) (F.F.transfer (e t) f)) +
      ∑ i ∈ univ.erase m, if X.D.leviElliptic i (X.D.project i t) then
        X.S i (X.D.project i t) (X.η i (X.D.project i t) t) else 0) ∧
  ∀ i, i ≠ m → ∀ s, X.D.leviElliptic i s → X.tr i s (u i) =
    ∑ t with X.D.project i t = s,
      endoscopicFactor (X.D.ambientElliptic t) (X.D.leviIndex i s) (X.D.ambientIndex t) • X.η i s t

end RealProperFibres

/-- IX.7.1(iii) and IX.7.5(1), on the transfer of a single stable distribution. -/
def RealFirstOrbitalStep : Prop :=
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (E : WeightedTransfer A W) (O : RealComponent A C) (R : RealInvariantRows O.N)
    (m : O.N.L) (P : RealIntegralDatum.{w,r,k,l} E.target C W)
    {Z : Type z} [AddCommGroup Z] [Module ℂ Z] (F : RealFirst.{0,0,w,r,k,l,p,z,x} C W Z)
    (δ : Dist E.target) (d : Module.Dual ℂ Z) (tr : (O.N.X m).Iac →ₗ[ℂ] Z) (f : C.Q)
    (X : RealProperFibres.{l,b,y,0,0,0} P.F.coeff (fun i => (O.N.X i).Iac) ℂ),
    let γ := O.dist (E.transfer.dualMap δ)
    let c := fun i => R.theta i O.N.top (O.test f)
    let I := O.N.onTest γ (representative O.N.tests (O.test f))
    (∀ v, R.I m γ v = d (tr v)) →
    ((P.row δ f = I ∧ F.first f = tr (c m) ∧ ∀ i, i ≠ m → ∀ v, X.lower i v = R.I i γ v) ∨
      X.Expands m (fun t => P.S.stable (realIntegralRow P.N (P.dist δ))
        (P.F.groupAt t) (P.F.transfer t f)) F d f c) →
    P.row δ f = d (F.first f) + ∑ i ∈ univ.erase m, X.lower i (c i) ∧
    ((∀ i, i ≠ m → ∀ v, X.lower i v = R.I i γ v) →
      P.row δ f - I = d (F.first f - tr (c m)) ∧ (F.first f = tr (c m) → P.row δ f = I))

/-- IX.7.2(iii) and IX.7.5(2). `F`, `B`, `Q` denote the first compact,
compact rational and rational maps at the fixed datum. -/
def RealFirstThetaStep : Prop :=
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (O : RealComponent A C) (R : RealInvariantRows O.N) (m : O.N.L), (∀ i, m ≤ i) →
    ∀ (ψ : ∀ i j, (O.N.X j).tests.Test →ₗ[ℂ] (O.N.X i).Iac)
      (q : ∀ i, (O.N.X i).Iac →ₗ[ℂ] (O.N.X m).Iac), q m = LinearMap.id →
      (∀ G g, R.φ m G g - ψ m G g = ∑ i ∈ univ.filter (m < ·), q i (ψ i G g)) →
      ∀ {Z : Type z} [AddCommGroup Z] [Module ℂ Z]
        (F B Q : RealFirst.{0,0,w,r,k,l,p,z,x} C W Z) (tr : (O.N.X m).Iac →ₗ[ℂ] Z) (f : C.Q)
        (X : RealProperFibres.{l,b,y,0,0,z} F.F.coeff (fun i => (O.N.X i).Iac) Z),
        let c := R.theta m O.N.top (O.test f)
        let b := fun i => O.N.C.compactTheta (ψ i) O.N.top (O.test f)
        ((F.first f = tr c ∧ B.first f = tr (b m) ∧ ∀ i, i ≠ m → ∀ v, X.lower i v = tr (q i v)) ∨
          X.Expands m (fun t => F.S.stable F.base (F.F.groupAt t) (F.F.transfer t f))
            B LinearMap.id f b) →
        F.first f = B.first f + ∑ i ∈ univ.erase m, X.lower i (b i) ∧
        (m ≠ O.N.top → (∀ i, i ≠ m → i ≠ O.N.top → ∀ v, X.lower i v = tr (q i v)) →
          X.lower O.N.top (b O.N.top) = Q.first f →
          F.first f - tr c = (B.first f - tr (b m)) + (Q.first f - tr (q O.N.top (b O.N.top))))

def RealFirstComparisonStatement : Prop :=
  RealIntegralLinkStatement → RealFirstOrbitalStep.{w,r,k,l,p,z,x,b,y} ∧
    RealFirstThetaStep.{w,r,k,l,p,z,x,b,y}

end Langlands.Stabilization.Local.Archimedean
