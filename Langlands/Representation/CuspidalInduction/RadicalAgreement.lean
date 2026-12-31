import Langlands.Representation.CuspidalInduction.RationalPairs
import Langlands.Representation.CuspidalInduction.LocalSection
import Langlands.Representation.CuspidalInduction.UnionSection

/-! For contracted subgroups an equivariant homomorphic lift agrees
with every depth splitting, including on common elements of different
radicals. Neither properness of the parabolic nor a kernel-order
hypothesis is needed for this compatibility. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* G} (ext : Extension q) [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) (x : T) {r : ℝ≥0}
    (j : SectionAt q (fun z => D.K z r))
    {P U P' U' : Subgroup G} {s : U →* E} {t : U' →* E}

include ext x in
theorem lift_agrees (h : Contracts P U) (hs : EquivariantLift q P U s) (a : U) :
    s a ∈ j.image := by
  have eq := h.unique ext hs
    (j.over_equiv (h.paired D x r) (fun z => D.isOpen z r) (stable D) h.1)
  rw [eq]
  exact j.over_mem _ _

include ext x in
theorem lift_value (h : Contracts P U) (hs : EquivariantLift q P U s) (a : U)
    (y : T) (b : D.K y r) (eq : a.val = b.val) :
    s a = j.lift y b :=
  j.unique (lift_agrees ext D x j h hs a) b (eq.symm.trans (hs.1.2 a).symm)

include ext D x j in
theorem radical_conjugate (h : Contracts P U) (k : Contracts P' U')
    (hs : EquivariantLift q P U s) (ht : EquivariantLift q P' U' t)
    (e : E) (a : U) (b : U') (eq : b.val = q e * a.val * (q e)⁻¹) :
    t b = e * s a * e⁻¹ := by
  apply j.injective (lift_agrees ext D x j k ht b)
    (j.conjugate _ _ (lift_agrees ext D x j h hs a) (stable D _))
  rw [map_mul,map_mul,map_inv,hs.1.2,ht.1.2,eq]

include ext D x j in
theorem radical_overlap (h : Contracts P U) (k : Contracts P' U')
    (hs : EquivariantLift q P U s) (ht : EquivariantLift q P' U' t)
    (a : U) (b : U') (eq : a.val = b.val) :
    s a = t b :=
  j.injective (lift_agrees ext D x j h hs a) (lift_agrees ext D x j k ht b)
    ((hs.1.2 a).trans (eq.trans (ht.1.2 b).symm))

end CuspidalInduction.Cover
