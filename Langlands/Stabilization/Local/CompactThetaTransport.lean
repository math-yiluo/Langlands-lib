import Langlands.Stabilization.Local.CompactTheta

/-! # Transport and symmetry of the compact theta maps -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.CompactSystem
open Endoscopy.SimultaneousTransfer

universe u v w t r s

variable {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    {κ : Type r} [PartialOrder κ] [Fintype κ] {B : κ → Tests.{u,v}}
    (C : CompactSystem A) (D : CompactSystem B)
    {V : Type t} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V) (ψ : ∀ H, (B H).Test →ₗ[ℂ] W)

/-- Transformation law for the ordinary weighted map. The test maps may
include contributions from several parabolics. -/
def OrdinaryChange (p : V →ₗ[ℂ] W)
    (q : ∀ (G : ι) (H : κ), (A G).Test →ₗ[ℂ] (B H).Test) : Prop :=
  ∀ G f, p (φ G f) = ∑ H, ψ H (q G H f)

/-- The corresponding law for a change on orbital classes which can mix Levis. -/
def MatrixChange (t : ∀ (L : ι) (K : κ), (A L).Q →ₗ[ℂ] (B K).Q)
    (q : ∀ (G : ι) (H : κ), (A G).Test →ₗ[ℂ] (B H).Test) : Prop :=
  ∀ G K f, ∑ L, t L K (C.cφ L G f) = ∑ H, D.cφ K H (q G H f)

/-- The compact map law for a reindexing of Levis, with a single map on
each orbital quotient. -/
def ReindexedChange (e : ι ≃ κ) (t : ∀ L, (A L).Q →ₗ[ℂ] (B (e L)).Q)
    (q : ∀ (G : ι) (H : κ), (A G).Test →ₗ[ℂ] (B H).Test) : Prop :=
  ∀ G L f, t L (C.cφ L G f) = ∑ H, D.cφ (e L) H (q G H f)

/-- Transport through the triangular expansion. The first conclusion allows
a matrix of constant terms and the second one allows conjugation of Levis. -/
def TransportStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    {κ : Type r} [PartialOrder κ] [Fintype κ] {B : κ → Tests.{u,v}}
    (C : CompactSystem A) (D : CompactSystem B)
    {V : Type t} [AddCommGroup V] [Module ℂ V]
    {W : Type s} [AddCommGroup W] [Module ℂ W]
    (φ : ∀ G, (A G).Test →ₗ[ℂ] V) (ψ : ∀ H, (B H).Test →ₗ[ℂ] W)
    (θ : Row A V) (η : Row B W), C.Recursion φ θ → D.Recursion ψ η →
    ∀ (p : V →ₗ[ℂ] W) (q : ∀ (G : ι) (H : κ), (A G).Test →ₗ[ℂ] (B H).Test),
    OrdinaryChange φ ψ p q →
    (∀ t, C.MatrixChange D t q → ∀ G x, p (θ G x) = ∑ H, η H (t G H x)) ∧
    (∀ e t, C.ReindexedChange D e t q → ∀ G x, p (θ G x) = η (e G) (t G x))

/-- The special cases for a fixed Levi system. A common change of tests can
preserve the row, induce normalized Weyl invariance, or give an intertwining
identity for a single multiplier on each test space. -/
def SymmetryStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {A : ι → Tests.{u,v}}
    (C D : CompactSystem A) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (φ ψ : ∀ G, (A G).Test →ₗ[ℂ] V) (θ η : Row A V), C.Recursion φ θ → D.Recursion ψ η →
    (∀ q, OrdinaryChange φ ψ LinearMap.id q →
      C.ReindexedChange D (Equiv.refl _) (fun _ => LinearMap.id) q → θ = η) ∧
    (∀ (p : Module.End ℂ V) q e t, OrdinaryChange φ ψ p q → C.ReindexedChange D e t q →
      ∀ G (h : e G = G) (a : ℂ), a ≠ 0 →
      (∀ x, (h ▸ t G x : (A G).Q) = a • x) →
      (∀ x, a⁻¹ • p (θ G x) = η G x) ∧
      (p = a • LinearMap.id → θ G = η G)) ∧
    (∀ (p : Module.End ℂ V) (d : ∀ G, Module.End ℂ (A G).Test)
      (t : ∀ L, Module.End ℂ (A L).Q),
      (∀ G f, p (φ G f) = φ G (d G f)) →
      (∀ G L f, t L (C.cφ L G f) = C.cφ L G (d G f)) →
      ∀ G x, p (θ G x) = θ G (t G x))

def CompactThetaTransportStatement : Prop :=
  TransportStatement.{u,v,w,t,r,s} ∧ SymmetryStatement.{u,v,w,t}

end Langlands.Stabilization.Local.CompactSystem
