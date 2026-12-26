import Langlands.Stabilization.Geometric.LeviComponentEmbedding
import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure

/-! # The Levi inside the ambient height group -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Topology
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 650000

universe u v w r

namespace Langlands.Stabilization.Geometric

attribute [local instance] Component.pointTopology GeometricTests.partTopology
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_secondCountable GlobalCentralTorus.domain_locallyCompact
  LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G}
    {V S : Finset (Place F)}

namespace GlobalLeviEmbedding

variable (m : GlobalLeviEmbedding M G) (Z : GlobalCentralTorus G) (V : Finset (Place F))
    (i : M.Index)

/-- Cut the image of the full product of Levi groups by the target height condition. -/
def ambientLevi : Subgroup (Z.domain V (G.indices V (m.index i))) :=
  (m.componentMap V i).range.subgroupOf (Z.domain V (G.indices V (m.index i)))

theorem closed_ambientLevi :
    IsClosed (m.ambientLevi Z V i : Set (Z.domain V (G.indices V (m.index i)))) :=
  (m.closed_componentMap V i).isClosed_range.preimage continuous_subtype_val

variable {m Z V} (L : Subgroup (Z.domain V (G.indices V (m.index i))))

/-- The two inclusions needed to compare conjugacy in the different height
subgroups. The rational point equation is stated for all diagonal points
that satisfy the source height condition. -/
structure HeightComparison (W : GlobalCentralTorus M) (S : Finset (Place F)) where
  e : W.domain S (M.indices S i) →* L
  closed : IsClosedEmbedding e
  forget : L →* M.ComponentPoints S (M.indices S i)
  injective : Function.Injective forget
  compatible : ∀ x, forget (e x) = x.val
  rational : ∀ (a : (M.component i).points) (ha : M.rationalAt S i a ∈ W.domain S (M.indices S i)),
    (e ⟨_,ha⟩).val.val = G.rationalAt V (m.index i) (rationalPoints.map (m.map i) a)

variable (c : m.Center Z W)

/-- Recover a Levi element from the image in the product of ambient groups. -/
def recover (h : L = m.ambientLevi Z V i) : L →* M.ComponentPoints V (M.indices V i) := by
  have hex (a : L) : ∃ x, m.componentMap V i x = a.val.val := (le_of_eq h) a.property
  choose s hs using hex
  exact ⟨⟨s,(m.closed_componentMap V i).injective (by rw [hs, map_one]; rfl)⟩,
    fun a b => (m.closed_componentMap V i).injective (by rw [hs, map_mul, hs, hs]; rfl)⟩

theorem recover_eq (h : L = m.ambientLevi Z V i) (a : L) :
    m.componentMap V i (recover i L h a) = a.val.val := by
  have ha : ∃ x, m.componentMap V i x = a.val.val := (le_of_eq h) a.property
  exact ha.choose_spec

/-- The comparison is forced by the actual subgroup in the target and the
map on global components. Equal place sets may be presented separately. -/
def Center.comparison (hv : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V)
    (h : L = m.ambientLevi Z V i) (hs : S = V) : HeightComparison (m := m) i L W S := by
  subst S
  have hmem : ∀ x, c.heightMap i hv x ∈ L := by
    intro x
    rw [h]
    exact ⟨x.val,rfl⟩
  let e := (c.heightMap i hv).codRestrict L hmem
  refine ⟨e, ?_, recover i L h, ?_, ?_, ?_⟩
  · have hL : IsClosed (L : Set (Z.domain V (G.indices V (m.index i)))) := by
      rw [h]; exact m.closed_ambientLevi Z V i
    exact hL.isClosedEmbedding_subtypeVal.of_comp_iff.mp (c.closed_heightMap i hv)
  · intro a b he
    apply Subtype.ext
    apply Subtype.ext
    exact (recover_eq i L h a).symm.trans
      ((congrArg (m.componentMap V i) he).trans (recover_eq i L h b))
  · intro a
    exact (m.closed_componentMap V i).injective (recover_eq i L h (e a))
  · intro a ha
    exact m.componentMap_rational V i a

end GlobalLeviEmbedding

namespace LeviInduction

variable {A : CoefficientCase.{u,v,w,r} F} {B : Type u} (I : LeviInduction A)
    (Q : UnipotentSeries I.M.D B) (y : B)

/-- Use the ambient Levi cut out by the target height condition. No choice
of embedding or inverse on its image is needed from the parabolic data. -/
def parabolicOfLevi (D : ParabolicFactors (I.Target Q y))
    (h : D.M = I.embedding.ambientLevi A.Z A.V (Q.P.rep y).i) : I.Parabolic Q y := by
  let J := I.center.comparison (Q.P.rep y).i D.M A.T.arch h I.places
  refine ⟨D,J.e,J.closed,J.forget,J.injective,J.compatible,?_⟩
  rw [Q.identity y, inv_one, one_mul]
  exact J.rational (Q.P.rep y).x (Q.P.rep y).heightPoint.property

end LeviInduction
end Langlands.Stabilization.Geometric
