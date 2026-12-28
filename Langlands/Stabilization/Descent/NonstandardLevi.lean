import Langlands.Endoscopy.Weighted.WeightedForms
import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # Extension of the nonstandard weighted identity to Levi subgroups -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Weighted

open Filter Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Endoscopy.Weighted.OrbitalGerm Endoscopy.Weighted.Unramified

universe u v w

/-- The two fixed dual centre quotient maps for corresponding proper
elliptic terms, identified on source and target as in III.3.6 (1). -/
structure CentreSquare (a b : ℚ) where
  X : Type w
  Y : Type w
  X' : Type w
  Y' : Type w
  [gx : CommGroup X]
  [gy : CommGroup Y]
  [gx' : CommGroup X']
  [gy' : CommGroup Y']
  f : X →* Y
  g : X' →* Y'
  [fin : Finite f.ker]
  [fin' : Finite g.ker]
  source : X ≃* X'
  target : Y ≃* Y'
  commutes : ∀ x, target (f x) = g (source x)
  first : a = (Nat.card f.ker : ℚ)⁻¹
  second : b = (Nat.card g.ker : ℚ)⁻¹

attribute [instance] CentreSquare.gx CentreSquare.gy CentreSquare.gx' CentreSquare.gy'

variable {A B A' B' : Tests.{u,v}}

/-- `E` is the tower on the cover, `H` the tower on the Levi. `L` and `K`
are the filters at the respective unipotent supports. -/
structure LeviCover (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B)
    (L : Filter A.Index) (K : Filter B.Index) where
  pull : B.Q →ₗ[ℂ] A.Q
  detects : ∀ f, pull f ∈ vanishing A L ↔ f ∈ vanishing B K
  U : Type w
  [finite : Fintype U]
  [inhabitedU : Nonempty U]
  adj : U → OrbitalTranslation A
  stable : ∀ u, ∀ᶠ i in L, (adj u).factor i = 1 ∧ A.eval ((adj u).index i) = A.eval i
  node : E.Node → H.Node
  primitive : ∀ n δ, δ ∈ geometricAt A L →
    (H.data (node n)).average (pull.dualMap δ) =
      (E.data n).average ((Fintype.card U : ℂ)⁻¹ • ∑ u, (adj u).onDist δ)
  branches : ∀ n, E.Proper n ≃ H.Proper (node n)
  child : ∀ n i, node (E.child n i) = H.child (node n) (branches n i)
  centres : ∀ n i, CentreSquare.{w} (E.weight n i) (H.weight (node n) (branches n i))

attribute [instance] LeviCover.finite LeviCover.inhabitedU

variable {E : Tower.{u,v,w} A} {H : Tower.{u,v,w} B} {L : Filter A.Index} {K : Filter B.Index}
  {E' : Tower.{u,v,w} A'} {H' : Tower.{u,v,w} B'} {L' : Filter A'.Index} {K' : Filter B'.Index}

/-- Transfer preserves the specified support upstairs, and the square with
the two covering pullbacks commutes on germs of tests. -/
structure LeviCover.Square (P : LeviCover E H L K) (Q : LeviCover E' H' L' K')
    (J : A'.Q →ₗ[ℂ] A.Q) (T : B'.Q →ₗ[ℂ] B.Q) : Prop where
  localizes : ∀ f ∈ vanishing A' L', J f ∈ vanishing A L
  commutes : ∀ f, J (Q.pull f) - P.pull (T f) ∈ vanishing A L

/-- The two assertions of VII.9.3 in the stable orbital quotients. -/
def NonstandardLeviStatement : Prop :=
  (∀ (A B : Tests.{u,v}) (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B)
    (L : Filter A.Index) (K : Filter B.Index) (P : LeviCover E H L K),
    (geometricAt A L).map P.pull.dualMap = geometricAt B K ∧
    ∀ n δ, δ ∈ geometricAt A L → H.s (P.node n) (P.pull.dualMap δ) = E.s n δ) ∧
  ∀ (A B A' B' : Tests.{u,v}) (E : Tower.{u,v,w} A) (H : Tower.{u,v,w} B)
    (E' : Tower.{u,v,w} A') (H' : Tower.{u,v,w} B')
    (L : Filter A.Index) (K : Filter B.Index) (L' : Filter A'.Index) (K' : Filter B'.Index)
    (P : LeviCover E H L K) (Q : LeviCover E' H' L' K')
    (J : A'.Q →ₗ[ℂ] A.Q) (T : B'.Q →ₗ[ℂ] B.Q), P.Square Q J T →
    ∀ (n : E.Node) (l : E'.Node) (c : ℂ),
      (∀ δ ∈ geometricAt A L, E.s n δ = c * E'.s l (J.dualMap δ)) →
      ∀ γ ∈ geometricAt B K, T.dualMap γ ∈ geometricAt B' K' ∧
        H.s (P.node n) γ = c * H'.s (Q.node l) (T.dualMap γ)

end Langlands.Stabilization.Descent.Nonstandard.Weighted
