import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.Covering.BrylinskiDeligne.MatsumotoKernel
import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.GroupScheme.SimplyConnected.Basic
import Langlands.GroupTheory.UniversalCentralExtension
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Steinberg presentation of a pinned group in rank one

For a split simply connected group with one simple root, the rank-one Steinberg group on
the signed Chevalley root generators presents the rational points after imposing torus
multiplicativity (Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Theorem 8(b)). Its
projection to the rational points has central kernel identified with Matsumoto's symplectic
symbol group by the torus defects at the simple root (Matsumoto 1969, Corollary 5.11 for
symplectic type, here in rank one). The projection is a universal central extension when the
field is infinite or finite with more than four elements and not with nine (Steinberg,
Chapter 7, Theorem 10).
-/

universe w u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory

/-- For a split simply connected group with exactly one simple root over a field `k`, and
every Chevalley model of the pinned root datum, three statements hold for the rank-one
Steinberg projection to the rational points: the torus-defect quotient maps bijectively; the
kernel of the projection from the Steinberg group is central and one multiplicative
equivalence from the symplectic symbol group onto it sends each symbol to the torus defect at
the simple root; and if `k` is infinite, or finite with more than four elements and not with
nine, the projection is a universal central extension among extensions with middle group in
`Type w`. -/
def PinnedRankOneSteinbergStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G),
    IsSimplyConnected G → p.base.support.card = 1 →
    ∀ {D : ChevalleyLieData p.rootDatum p.base} (M : D.toChevalleyData.ChevGroup k),
      Function.Bijective (pinnedTorusDefectProjection p M .one) ∧
      SteinbergGroup.HasMatsumotoKernel (pinnedSteinbergProjection p M .one)
        {a | a ∈ p.base.support} (SymplecticSteinbergK2.symbol (F := k)) ∧
      ((Infinite k ∨ (4 < Nat.card k ∧ Nat.card k ≠ 9)) →
        IsUniversalCentralExtension.{w} (pinnedSteinbergProjection p M .one))

end Langlands.Covering.BrylinskiDeligne
