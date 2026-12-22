import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Constant terms of stable compact theta, MW VIII.2.3 -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r t k z l m n p

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)

/-- Include the identity summand in the elliptic expansion. -/
abbrev Param (G : ι) := Option (S.Proper G)

def groupAt (G : ι) : S.Param G → ι
  | none => G
  | some s => S.child G s

def indexAt (G : ι) : S.Param G → ℂ
  | none => 1
  | some s => S.coeff G s

def inputAt (G : ι) (x : (A G).Q) : ∀ s : S.Param G, (A (S.groupAt G s)).Q
  | none => x
  | some s => S.lift (S.child G s) (S.transfer G s x)

variable {κ : Type l} [Fintype κ] {C D : κ → Tests.{u,v}}
    (T : StableSystem.{u,v,l,m,k} C D W)

/-- Split spaces and dual centres for the descent from the fixed Levi M to R.
The index `κ` includes the Levi spaces needed for all the smaller groups.
`occurs` selects those of a given ambient group. -/
structure Coordinates (ι : Type w) (κ : Type l) (E : Type z)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H : Type n) [Group H] where
  occurs : ι → Finset κ
  aG : ι → Submodule ℝ E
  aR : Submodule ℝ E
  aM : Submodule ℝ E
  aL : κ → Submodule ℝ E
  ZG : ι → Subgroup H
  ZM : Subgroup H
  ZL : κ → Subgroup H

namespace Coordinates
variable {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type n} [Group H] (P : Coordinates ι κ E H)

def d (G : ι) (L : κ) : ℂ := if L ∈ P.occurs G then
  (Weighted.descentD (P.aG G) P.aR P.aM (P.aL L) : ℝ) else 0

def e (G : ι) (L : κ) : ℂ := if L ∈ P.occurs G then
  (Weighted.descentE (P.aG G) P.aR P.aM (P.aL L) (P.ZG G) P.ZM (P.ZL L) : ℝ) else 0

/-- The weight of a transfer followed by stable descent. -/
def left (G : ι) (b : S.Param G × κ) : ℂ :=
  S.indexAt G b.1 * P.e (S.groupAt G b.1) b.2

/-- The weight of ordinary descent followed by a transfer. -/
def right (G : ι) (b : Σ L, T.Param L) : ℂ := P.d G b.1 * T.indexAt b.1 b.2

/-- Fibre of the parameter projection on contributing terms. -/
def fibre (G : ι) (π : S.Param G × κ → Σ L, T.Param L) (b : Σ L, T.Param L) :=
  univ.filter fun a => π a = b ∧ P.left S G a ≠ 0

/-- The transfer of a constant term and the constant term of a transfer
agree on stable classes after identifying the Levi. At the identity on
the left the agreement is required on ordinary classes. -/
def Compatible (c : ∀ G L, (A G).Q →ₗ[ℂ] (C L).Q) (G : ι)
    (a : S.Param G × κ) (b : Σ L, T.Param L) : Prop :=
  ∃ h : a.2 = T.groupAt b.1 b.2, ∀ x : (A G).Q,
    let y : (C (T.groupAt b.1 b.2)).Q := h ▸ c (S.groupAt G a.1) a.2 (S.inputAt G x a.1)
    let y' := T.inputAt b.1 (c G b.1 x) b.2
    (a.1 = none → y = y') ∧ T.proj _ y = T.proj _ y'

/-- The finite reindexing data of II.1.14. The per-term weight is constant
on a fibre and multiplication by its cardinality gives the ordinary weight. -/
def Reindex (c : ∀ G L, (A G).Q →ₗ[ℂ] (C L).Q) : Prop :=
  ∀ G, ∃ (π : S.Param G × κ → Σ L, T.Param L) (w : (Σ L, T.Param L) → ℂ),
    (∀ b, ((P.fibre S T G π b).card : ℂ) * w b = P.right T G b) ∧
    ∀ a, P.left S G a ≠ 0 → P.left S G a = w (π a) ∧ Compatible S T c G a (π a)

/-- Stable descent from ordinary descent, transfer reindexing and stability
of the lower terms where a transfer on the left is proper. -/
def StableDescentStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {κ : Type l} [Fintype κ] {C D : κ → Tests.{u,v}}
    (T : StableSystem.{u,v,l,m,k} C D W)
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type n} [Group H] (P : Coordinates ι κ E H)
    {V : Type t} [AddCommGroup V] [Module ℂ V] {U : Type p} [AddCommGroup U] [Module ℂ U]
    (base : Row A V) (base' : Row C U) (p : V →ₗ[ℂ] U)
    (c : ∀ G L, (A G).Q →ₗ[ℂ] (C L).Q),
    P.Reindex S T c → (∀ G s L, P.left S G (some s, L) ≠ 0 → T.Descends base' L) →
    (∀ G x, p (base G x) = ∑ L, P.d G L • base' L (c G L x)) →
    ∀ G x, p (S.subtract base G x) = ∑ L, P.e G L • T.subtract base' L (c G L x)

end Coordinates
end Langlands.Stabilization.Local.StableSystem
