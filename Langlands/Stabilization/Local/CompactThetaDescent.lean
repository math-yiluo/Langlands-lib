import Langlands.Stabilization.Local.CompactThetaTransport
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Constant terms of compact theta, MW VIII.1.6 -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.CompactSystem
open Endoscopy.SimultaneousTransfer Weighted GMFamily

universe u v w t r s z

/-- Two families of Levis, those above `M` and those above `M'`, and the
inclusion between them. Split components reverse the Levi order. -/
structure DescentGeometry (ι : Type w) [PartialOrder ι] (κ : Type r) [PartialOrder κ]
    (E : Type z) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  j : ι ↪o κ
  b : κ → Submodule ℝ E
  anti : Antitone b
  m : Submodule ℝ E
  m' : Submodule ℝ E
  le_m : ∀ G, b (j G) ≤ m
  le_m' : ∀ H, b H ≤ m'
  sub : m ≤ m'
  roots : ι → Finset E
  ξ : ι → E
  mem : ∀ G, ξ G ∈ m' ⊓ mᗮ

namespace DescentGeometry

variable {ι : Type w} [PartialOrder ι] {κ : Type r} [PartialOrder κ]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : DescentGeometry ι κ E)

/-- The two descent coefficients, extended by zero outside their intervals. -/
def d (G : ι) (H : κ) : ℝ :=
  if H ≤ S.j G then descentD (S.b (S.j G)) S.m' S.m (S.b H) else 0

def innerD (G L : ι) (K H : κ) : ℝ :=
  if L ≤ G ∧ K ≤ S.j L ∧ K ≤ H ∧ H ≤ S.j G then
    descentD (S.b (S.j G)) (S.b K) (S.b (S.j L)) (S.b H) else 0

/-- The projection of the auxiliary point along `m` for the pair `L,K`.
Only its value for nonzero `d L K` is used. -/
def innerPoint (G L : ι) (K : κ) : E :=
  if h : ∃ x : E, x ∈ S.b K ⊓ (S.b (S.j L))ᗮ ∧
      x - S.ξ G ∈ S.m ⊓ (S.b (S.j L))ᗮ then h.choose else 0

/-- The section for the ordinary constant term. -/
def Q (G : ι) (H : κ) : Finset E :=
  descentSection (S.roots G) S.m (S.b (S.j G)) (S.ξ G) (S.b H)

/-- The section arising on taking a constant term of a compact map. -/
def innerQ (G L : ι) (K H : κ) : Finset E :=
  descentSection (S.roots G) (S.b (S.j L)) (S.b (S.j G)) (S.innerPoint G L K) (S.b H)

variable [Fintype ι] [Fintype κ]

/-- The coefficient identity of MW II.1.7(5) in summed form. -/
def ProductLaw : Prop :=
  ∀ G K H, K ≤ H → ∑ L, S.d L K * S.innerD G L K H = S.d G H

/-- The compact descent law of VIII.1.4(1) for the inner sections. -/
def CompactDescent {A : ι → Tests.{u,v}} {B : κ → Tests.{u,v}}
    (C : CompactSystem A) (D : CompactSystem B)
    (ct : ∀ L K, (A L).Q →ₗ[ℂ] (B K).Q)
    (test : ∀ G H, Finset E → (A G).Test →ₗ[ℂ] (B H).Test) : Prop :=
  ∀ G L K, L ≤ G → S.d L K ≠ 0 → ∀ f,
    ct L K (C.cφ L G f) = ∑ H, (S.innerD G L K H : ℂ) •
      D.cφ K H (test G H (S.innerQ G L K H) f)

/-- Equality of the two sections (9), followed by the lemma of VIII.1.6. -/
def CompactThetaDescentStatement : Prop :=
  ∀ {ι : Type w} [PartialOrder ι] [Fintype ι] {κ : Type r} [PartialOrder κ] [Fintype κ]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : DescentGeometry ι κ E), S.ProductLaw →
    (∀ G L K H, S.d L K * S.innerD G L K H ≠ 0 → S.innerQ G L K H = S.Q G H) ∧
    ∀ {A : ι → Tests.{u,v}} {B : κ → Tests.{u,v}} (C : CompactSystem A) (D : CompactSystem B)
      {V : Type t} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]
      (φ : ∀ G, (A G).Test →ₗ[ℂ] V) (ψ : ∀ H, (B H).Test →ₗ[ℂ] W)
      (θ : Row A V) (η : Row B W), C.Recursion φ θ → D.Recursion ψ η →
    ∀ (p : V →ₗ[ℂ] W) (ct : ∀ L K, (A L).Q →ₗ[ℂ] (B K).Q)
      (test : ∀ G H, Finset E → (A G).Test →ₗ[ℂ] (B H).Test),
    (∀ G f, p (φ G f) = ∑ H, (S.d G H : ℂ) • ψ H (test G H (S.Q G H) f)) →
    S.CompactDescent C D ct test →
    ∀ G x, p (θ G x) = ∑ H, (S.d G H : ℂ) • η H (ct G H x)

end DescentGeometry
end Langlands.Stabilization.Local.CompactSystem
