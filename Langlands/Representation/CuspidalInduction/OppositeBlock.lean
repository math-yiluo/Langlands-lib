import Langlands.Representation.CuspidalInduction.DepthLink
/-! The opposite fixed space of the flat component is isotypic for the
same Levi type. The proof only uses an isomorphism on irreducibles. -/
noncomputable section
namespace CuspidalInduction.Blocks
universe uk
variable {κ : Type uk} [Field κ]
open Langlands CategoryTheory Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep
universe u
variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    (hG : InvertibleProOrder κ G) (hL : InvertibleProOrder κ L)
    {ι : L →* G} (D : Parahoric.Pair ι) (p : D.IsProduct)
    (N : S κ L) (hi : N.IsIrreducible) (X : S κ G)

def oppositeMap : (res D hG).obj X ⟶ (pull ι D.cont).obj X :=
  ofHom { toLinearMap := (avg hG X D.V).comp (hom (op D hG X)).range.toSubmodule.subtype
          isIntertwining' l := LinearMap.ext fun x => avg_normalizer hG X D.V (D.normV l) x.val }

omit [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L] in
include p in
theorem opposite_lift (simple : X.IsIrreducible) (active : Nontrivial ((res D hG).obj X))
    (w : X) (fixed : w ∈ fixedVectors X.representation D.V) :
    ∃ y : (res D hG).obj X, hom (oppositeMap hG D X) y = w := by
  obtain ⟨hu,hq⟩ := (res_iff D hG p X simple).mp active
  obtain ⟨y,e⟩ := (resOp_bijective D hG p X).surjective (hom (project D hG X) w)
  have eq : avg hG X D.U (avg hG X D.V y.val) = avg hG X D.U (avg hG X D.V w) := congrArg Subtype.val e
  rw [avg_id hG X D.V (x := w) (fun g hg => fixed ⟨g,hg⟩)] at eq
  exact ⟨y,(opposite D hG p X simple hu hq).injOn
    (show avg hG X D.V y.val ∈ fixedVectors X.representation D.V from
      fun g => avg_fixed hG X D.V g.property _) fixed eq⟩

include p hi hL in
theorem opposite_type (v : X) (hv : v ∈ flat hG D N X)
    (fixed : v ∈ fixedVectors X.representation D.V) :
    v ∈ block N ((pull ι D.cont).obj X) := by
  let T := (ind D hG).obj N
  have active : Nontrivial ((res D hG).obj T) :=
    (nontrivial_res_iff_ind D hG hL p T (ind_irreducible D hG hL p N hi)).mpr ⟨N,hi,⟨Iso.refl _⟩⟩
  have le : flat hG D N X ≤ (block N ((pull ι D.cont).obj X)).comap (avg hG X D.V) := by
    apply least
    intro f w
    change avg hG X D.V (hom f w) ∈ block N ((pull ι D.cont).obj X)
    rw [← avg_natural hG D.V (hom f)]
    obtain ⟨y,e⟩ := opposite_lift hG D p T (ind_irreducible D hG hL p N hi) active
      (avg hG T D.V w) (fun g => avg_fixed hG T D.V g.property _)
    have hy : hom (oppositeMap hG D T) y ∈ block N ((pull ι D.cont).obj T) := by
      have a : N ≅ (res D hG).obj T := ((resIndIso D hG hL p).app N).symm
      rw [change a]
      exact copy (oppositeMap hG D T) y
    exact map ((pull ι D.cont).map f) (show avg hG T D.V w ∈ block N ((pull ι D.cont).obj T)
      from e ▸ hy)
  have h : avg hG X D.V v ∈ block N ((pull ι D.cont).obj X) := le hv
  rwa [avg_id hG X D.V (x := v) (fun g hg => fixed ⟨g,hg⟩)] at h

end CuspidalInduction.Blocks
