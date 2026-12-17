import Langlands.Ngo.Counting.TorsorRealization.Objects
import Langlands.Ngo.Counting.TorsorRealization.Arrows

/-! # Descent of arrows matching geometric sections -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.PresheafTorsor
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Counting.Realization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open GaloisPoint Langlands.ProfiniteCohomology

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (CommRingCat.of k))}
  {X : Over (Spec (CommRingCat.of k))}

local notation "Ω" => AlgebraicClosure k
local notation "Δ" => Gal(AlgebraicClosure k/k)

variable [a : SchemeAction G.toGrp X] (A B : QuotientObject G.toGrp X)

/-- A larger field of definition gives the same geometric section. -/
theorem enlarge {E L : IntermediateField k Ω} (h : E ≤ L)
    (x : A.P.F.obj (op (ringTest k E))) :
    A.P.F.map (ringTestMap k L.val).op
        (A.P.F.map (ringTestMap k (IntermediateField.inclusion h)).op x) =
      A.P.F.map (ringTestMap k E.val).op x := by
  rw [← Functor.map_comp_apply, ← op_comp, ← ringTestMap_comp]
  rfl

variable [Finite k]

/-- Over a common field of definition the Galois twists determine the
transition functions on every pair of lifts. -/
theorem matching_over (E : IntermediateField k Ω) [FiniteDimensional k E]
    (x : A.P.F.obj (op (ringTest k E))) (y : B.P.F.obj (op (ringTest k E)))
    (hm : sectionPoint k G A (A.P.F.map (ringTestMap k E.val).op x) =
      sectionPoint k G B (B.P.F.map (ringTestMap k E.val).op y))
    (hc : ∀ g, sectionTwist k G A (A.P.F.map (ringTestMap k E.val).op x) g =
      sectionTwist k G B (B.P.F.map (ringTestMap k E.val).op y) g) :
    ∃! f : A ⟶ B, f.e.hom.app _ (A.P.F.map (ringTestMap k E.val).op x) =
      B.P.F.map (ringTestMap k E.val).op y := by
  have : Finite E := Module.finite_of_finite k
  obtain ⟨hf, hfp, hs⟩ := cover_field E
  have := epi_geom E
  have hm' : (A.a.app _ x).down = (B.a.app _ y).down := by
    apply (cancel_epi (ringTestMap k E.val)).mp
    rw [pull_point E A x, pull_point E B y, hm]
  have hc' {V : Over (Spec (CommRingCat.of k))} (s t : V ⟶ ringTest k E) :
      (A.P.action.cocycle x).toFun s t = (B.P.action.cocycle y).toFun s t := by
    refine Cocycle.toFun_eq_of_galois_eq _ _ ?_ s t
    intro σ
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
    apply (cancel_epi (ringTestMap k E.val)).mp
    rw [pull_twist E A x, pull_twist E B y, hc]
  obtain ⟨f, hf⟩ := arrow_of_sections (A := A) (B := B) x y hm' hc'
  refine ⟨f, by simp only [NatTrans.naturality_apply, hf], ?_⟩
  intro g hg
  apply hom_ext (A := A) (B := B) x
  apply section_injective B.P (ringTestMap k E.val)
  rw [hf, ← NatTrans.naturality_apply, hg]

variable [LocallyOfFiniteType G.X.hom] [IsSmoothRep (pointModule k G)]

/-- Matching geometric data determine a unique arrow carrying one
section to the other. -/
theorem matching (hd : TorsorDescentStatement.{u})
    (x : GeoSection k G A) (y : GeoSection k G B)
    (hm : sectionPoint k G A x = sectionPoint k G B y)
    (hc : ∀ g, sectionTwist k G A x g = sectionTwist k G B y g) :
    ∃! f : A ⟶ B, f.e.hom.app _ x = y := by
  obtain ⟨E, hE, x₀, hx⟩ := ((hd k G X A).2 x).1
  obtain ⟨F, hF, y₀, hy⟩ := ((hd k G X B).2 y).1
  let L := E ⊔ F
  have he : E ≤ L := le_sup_left
  have hf : F ≤ L := le_sup_right
  rw [← hx, ← hy, ← enlarge A he x₀, ← enlarge B hf y₀] at hm hc ⊢
  exact matching_over A B L _ _ hm hc

end Langlands.Ngo.Counting.Realization
