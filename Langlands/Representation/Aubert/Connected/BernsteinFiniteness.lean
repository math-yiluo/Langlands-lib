import Langlands.Representation.Homological.RegularExt
import Langlands.Representation.Aubert.General.RationalAubertFunctor
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # Finiteness for regular Ext on the connected rational point group -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme SmoothRep
open Langlands.AlgebraicGeometry.PointTopology

/-- Regular Ext with the evaluation topology and the representation universes
of the rational Aubert functor. The input is resolved in all smooth representations. -/
abbrev rationalRegularExt {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (n : ℕ) :
    (aubertReps.{u,v} hG)ᵒᵖ ⥤ aubertReps.{u,v} hG := by
  have := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : T2Space k := BruhatTits.localField_t2Space k
  have : IsTopologicalGroup (RationalPoint k G.X) := rationalPoint_isTopologicalGroup k G
  have : LocallyCompactSpace (RationalPoint k G.X) := rationalPoint_locallyCompactSpace k G
  have : T2Space (RationalPoint k G.X) := rationalPoint_t2Space k G
  have : TotallyDisconnectedSpace (RationalPoint k G.X) :=
    rationalPoint_totallyDisconnectedSpace_of_localField k G.X
  exact regularExt.{u,max (u+1) v} (RationalPoint k G.X) n

/-- The degreewise finiteness needed to restrict the output to finite length. -/
def RationalRegularExtFiniteLength {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) : Prop :=
  haveI := hG.isAffineHom
  letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
  ∀ (n : ℕ) (X : aubertReps.{u,v} hG), X.HasFiniteLength →
    ((rationalRegularExt.{u,v} hG n).obj (op X)).HasFiniteLength

/-- Finite length of each degree for arbitrary finite-length input, including
objects with constituents in more than one support size. -/
def RationalRegularExtFiniteLengthStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G), RationalRegularExtFiniteLength.{u,v} hG

end Langlands.Aubert.General.RationalPointFamily
