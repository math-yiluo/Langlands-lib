import Langlands.Stabilization.Local.CompactTheta
import Langlands.Stabilization.Coefficient.Global

/-! # Stable compact theta and stable compact weighted integrals, MW VIII.2 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic Endoscopy.SimultaneousTransfer

universe u v w r t k

/-- The ambient and Levi data determining one coefficient of the subtraction. -/
structure EllipticPair (W : Type k) [Group W] [TopologicalSpace W] where
  ambient : TwistedMatrixLGroup W
  a : W → ComplexGL ambient.n
  D : EndoscopicDatum ambient a
  elliptic : D.IsElliptic
  levi : TwistedMatrixLGroup W
  b : W → ComplexGL levi.n
  E : EndoscopicDatum levi b
  leviElliptic : E.IsElliptic

/-- One node for each ambient space used in the recursion, with a fixed bottom
Levi. `Proper G` indexes the nonidentity parameters with elliptic datum. -/
structure StableSystem {ι : Type w} (A B : ι → Tests.{u,v})
    (W : Type k) [Group W] [TopologicalSpace W] where
  proj : ∀ G, (A G).Q →ₗ[ℂ] (B G).Q
  onto : ∀ G, Function.Surjective (proj G)
  dim : ι → ℕ
  Proper : ι → Type r
  [finite : ∀ G, Fintype (Proper G)]
  child : ∀ G, Proper G → ι
  smaller : ∀ G s, dim (child G s) < dim G
  pair : ∀ G, Proper G → EllipticPair W
  rows : ∀ G s, Matching (A G) (B (child G s))
  transfer : ∀ G s, (A G).Q →ₗ[ℂ] (B (child G s)).Q
  isTransfer : ∀ G s, (rows G s).IsTransfer (transfer G s)

attribute [instance] StableSystem.finite

namespace StableSystem
open CompactSystem

variable {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]

def coeff (G : ι) (s : S.Proper G) : ℂ :=
  (Coefficient.iLevi (S.pair G s).D (S.pair G s).E : ℚ)

/-- A lift of stable orbital classes to ordinary ones. -/
def lift (G : ι) : (B G).Q →ₗ[ℂ] (A G).Q :=
  ((S.proj G).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (S.onto G))).choose

variable (base : Row A V)

/-- One subtraction on ordinary classes using lifts in the smaller groups. -/
def step (G : ι) (lower : ∀ H, S.dim H < S.dim G → (A H).Q →ₗ[ℂ] V) :
    (A G).Q →ₗ[ℂ] V :=
  base G - ∑ s : S.Proper G, S.coeff G s •
    (lower (S.child G s) (S.smaller G s)).comp ((S.lift (S.child G s)).comp (S.transfer G s))

/-- Recursive subtraction before passage to the stable quotient. -/
def subtract : Row A V := (measure S.dim).wf.fix (S.step base)

/-- The choice of stable values from the recursive construction. -/
def stable : Row B V := fun G => (S.subtract base G).comp (S.lift G)

/-- The recursion evaluated on ordinary inputs, using genuine stable maps below. -/
def Formula (F : Row B V) : Prop := ∀ G x,
  F G (S.proj G x) = base G x - ∑ s : S.Proper G,
    S.coeff G s • F (S.child G s) (S.transfer G s x)

/-- Stability of a map at a single node. -/
def Descends (G : ι) : Prop := LinearMap.ker (S.proj G) ≤ LinearMap.ker (S.subtract base G)

/-- MW VIII.2.2(1), with `pst` on the almost compact quotient of the bottom Levi. -/
def stableTheta {U : Type*} [AddCommGroup U] [Module ℂ U] (pst : U →ₗ[ℂ] V)
    (θ : Row A U) : Row A V := S.subtract (fun G => pst.comp (θ G))

/-- MW VIII.2.5 for a fixed stable geometric distribution on the bottom Levi. -/
def stableIntegral (cI : Row A ℂ) : Row A ℂ := S.subtract cI

/-- The raw identity, the descent criterion at each group, independence of lifts
at stable lower groups, and the characterization of the simultaneous stable solution. -/
def StableThetaStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W) {V : Type t} [AddCommGroup V] [Module ℂ V]
    (base : Row A V),
  (∀ G x, S.subtract base G x = base G x - ∑ s : S.Proper G,
    S.coeff G s • S.stable base (S.child G s) (S.transfer G s x)) ∧
  (∀ G, S.Descends base G ↔ ∀ x, S.stable base G (S.proj G x) = S.subtract base G x) ∧
  (∀ G, (∀ s, S.Descends base (S.child G s)) → ∀ x
      (y : ∀ s, (A (S.child G s)).Q), (∀ s, S.proj (S.child G s) (y s) = S.transfer G s x) →
    S.subtract base G x = base G x - ∑ s : S.Proper G,
      S.coeff G s • S.subtract base (S.child G s) (y s)) ∧
  (∀ F : Row B V, S.Formula base F ↔ (∀ G, S.Descends base G) ∧ F = S.stable base)

end StableSystem
end Langlands.Stabilization.Local
