import Langlands.Stabilization.Local.Archimedean.RealGeometricComparison
import Langlands.Stabilization.Local.Archimedean.RealThetaFibres
import Langlands.Stabilization.Local.Archimedean.RealComponentSupport

/-! # Both differences and compactness on a real K-space (MW IX.7.4) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Archimedean
open Weighted

universe w r k l p z x b y u a j t

/-- Coordinates for the geometric and theta links. `K` indexes components,
`L` Levi spaces and `J` relevant elliptic endoscopic data. -/
structure RealKData (A C : Tests.{0,0}) (W : Type k) [Group W] [TopologicalSpace W] where
  K : Type u
  [finiteK : Fintype K]
  L : Type a
  [order : PartialOrder L]
  [bot : OrderBot L]
  [top : OrderTop L]
  [finiteL : Fintype L]
  proper : (⊥ : L) ≠ ⊤
  V : L → Type z
  [addV : ∀ i, AddCommGroup (V i)]
  [moduleV : ∀ i, Module ℂ (V i)]
  O : K → RealComponent A C
  S : RealLeviSlots O V
  chart : ∀ p, RealComponentChart O (V ⊥) p
  c : ∀ i, C.Q →ₗ[ℂ] V i
  c' : ∀ i, C.Q →ₗ[ℂ] V i
  B : ∀ i, C.Q →ₗ[ℂ] V i
  B' : ∀ i, C.Q →ₗ[ℂ] V i
  Q : ∀ i, V i →ₗ[ℂ] V ⊥
  Q' : ∀ i, V i →ₗ[ℂ] V ⊥
  J : Type j
  [finiteJ : Fintype J]
  E : J → WeightedTransfer A W
  U : ∀ e, Submodule ℂ (Dist (E e).target)
  P : ∀ e, RealIntegralDatum.{w,r,k,l} (E e).target C W
  R : ∀ e H, RealInvariantRows ((P e).N H)
  X : ∀ (_ : ∀ e, U e) (_ : C.Q) e, LinkExpansion.{a,l,z,b,y} (P e).F.coeff V
  Z : J → Type t
  [addZ : ∀ e, AddCommGroup (Z e)]
  [moduleZ : ∀ e, Module ℂ (Z e)]
  tr : ∀ e, V ⊥ →ₗ[ℂ] Z e
  F : ∀ e, RealFirst.{0,0,w,r,k,l,p,t,x} C W (Z e)
  Y : ∀ e, RealThetaFibres.{0,0,w,r,k,l,p,t,x,a,b,z,y} (F e) V

attribute [instance] RealKData.finiteK RealKData.order RealKData.bot RealKData.top RealKData.finiteL
  RealKData.addV RealKData.moduleV RealKData.finiteJ RealKData.addZ RealKData.moduleZ

namespace RealKData
variable {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W)

def transfer := leviTransferSum D.E D.U

def rational := (D.Q ⊤).comp (D.B ⊤)

def endoscopicRational := (D.Q' ⊤).comp (D.B ⊤)

/-- The equality of invariant weighted integrals in (Hyp), on every
presentation by transfers of regular stable distributions. -/
def Hyp : Prop :=
  ∀ (d : ∀ e, D.U e) f, ∑ e, (D.P e).invariant (D.R e) (d e) f = D.S.ordinary (D.transfer d) f

/-- Comparison at the smaller pairs entering the two links. -/
def Induction : Prop :=
  (∀ i, i ≠ ⊥ → D.c' i = D.c i) ∧
  (∀ d f i, i ≠ ⊤ → ∀ v, ∑ e, (D.X d f e).lower i v = D.S.row (D.transfer d) i v) ∧
  (∀ i, i ≠ ⊥ → D.B' i = D.B i) ∧ (∀ i, i ≠ ⊤ → D.Q' i = D.Q i)

/-- Component and transfer coordinates, stable links over the fibres,
and ordinary theta composition. -/
def Links : Prop :=
  D.S.Coordinates D.c ∧
  (∀ (d : ∀ e, D.U e) f e, (D.P e).Fibres (D.R e) (d e) f (fun i => D.c' i f) (D.X d f e)) ∧
  (∀ e, (D.Y e).Assembles D.B') ∧ (∀ e, (D.Y e).Expands) ∧
  Function.Injective (fun x => fun e => D.tr e x) ∧
  (∀ e f, D.tr e (D.c' ⊥ f) = (D.F e).first f) ∧
  (∀ e i v, D.tr e (D.Q' i v) = (D.Y e).lower i v) ∧
  (∀ f, D.c ⊥ f = ∑ i, D.Q i (D.B i f)) ∧ D.Q ⊥ = LinearMap.id

/-- Boundedness, transfer of escaping regular distributions, finite types
and identification of the bottom row with evaluation in each component. -/
def Support : Prop :=
  (∀ p, (D.O p).N.Bounded) ∧ (∀ p, (D.chart p).Matches D.E D.U D.P) ∧
  (∀ f p, (D.chart p).proj (D.c' ⊥ f - D.c ⊥ f) ∈ (D.O p).M.finiteClasses) ∧
  (∀ p, ∀ δ ∈ (D.chart p).regular, D.S.row ((D.chart p).embed δ) ⊥ = (D.chart p).eval δ)

end RealKData

/-- IX.7.4(1)–(2), compactness, and the implication from comparison of
compact theta to comparison of the compact integrals on the transfer range. -/
def RealKGeometryStatement : Prop :=
  RealGeometricComparisonStatement.{w,r,k,l,j,u,a,z,b,y} →
  RealThetaFibresStatement.{0,0,w,r,k,l,p,t,x,a,b,z,y,j} →
  RealComponentSupportStatement.{w,r,k,l,j,u,z} →
  RealIntegralLinkStatement → LinkExpansion.RegroupStatement.{a,l,z,b,y} →
  RealCompactIntegralStatement.{0} → RealStableIntegralStatement.{w,r,k} →
  StableOrbitalComparisonStatement.{w,r,k,0} →
  EndoscopicFamily.EndoscopicThetaStatement.{0,0,w,r,0,k,l,0} →
  RealFirstIntegralStatement.{w,r,k,l} → RealSupportDetectionStatement →
  ∀ {A C : Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (D : RealKData.{w,r,k,l,p,z,x,b,y,u,a,j,t} A C W),
    D.Hyp → D.Induction → D.Links → D.Support →
    (∀ (d : ∀ e, D.U e) f, (∑ e, (D.P e).row (d e) f) - realComponentSum D.O (D.transfer d) f =
      D.S.row (D.transfer d) ⊥ (D.c' ⊥ f - D.c ⊥ f)) ∧
    (∀ f, D.c' ⊥ f - D.c ⊥ f = (D.B' ⊥ f - D.B ⊥ f) +
      (D.endoscopicRational f - D.rational f)) ∧
    (∀ f, D.c' ⊥ f - D.c ⊥ f ∈ realCompactClasses D.chart) ∧
    (D.c' ⊥ = D.c ⊥ → ∀ G : Dist A →ₗ[ℂ] Dist C,
      (∀ d, G (D.transfer d) = ∑ e, (D.P e).row (d e)) →
      ∀ γ ∈ LinearMap.range D.transfer, G γ = realComponentSum D.O γ)

end Langlands.Stabilization.Local.Archimedean
