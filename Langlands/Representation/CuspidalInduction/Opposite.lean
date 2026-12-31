import Langlands.Representation.CuspidalInduction.Smaller
import Langlands.Representation.CuspidalInduction.Statement
import Langlands.Representation.Parahoric.Coefficients.Irreducible
import Langlands.Representation.OrbitSpan

/-! Corollary 4.4. A single opposite-fixed vector generates the simple.
Averaging its translates proves surjectivity and also detects the kernel. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Langlands.SmoothRep CategoryTheory
universe u k
variable {κ : Type k} [Field κ] {G L : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group L] [TopologicalSpace L] {ι : L →* G} (D : Parahoric.Pair ι)
    (hG : InvertibleProOrder κ G) (prod : D.IsProduct) (N : S κ G) (irr : N.IsIrreducible)

include prod irr in
theorem test_opposite {v : N} (nv : v ≠ 0) (hv : v ∈ fixedVectors N.representation D.V)
    {W : Submodule κ N} (test : ∀ l : L, avg hG N D.U (N.representation (ι l) v) ∈ W) :
    fixedVectors N.representation D.U ≤ W := by
  have all : (⊤ : Submodule κ N) ≤ W.comap (avg hG N D.U) := by
    rw [← span_range_orbit_eq_top irr nv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    obtain ⟨⟨a,l,b⟩,eq⟩ := prod.2.2.2 g
    change a.val * ι l * b.val = g at eq
    change avg hG N D.U (N.representation g v) ∈ W
    rw [← eq,map_mul,Module.End.mul_apply,show N.representation b.val v = v from hv b,
      map_mul,Module.End.mul_apply,avg_apply hG N D.U a.property]
    exact test l
  intro x hx
  have h : avg hG N D.U x ∈ W := all Submodule.mem_top
  rwa [avg_id hG N D.U (fun g hg => hx ⟨g,hg⟩)] at h

include prod irr in
theorem opposite (hu : Occurs N.representation D.U) (hv : Occurs N.representation D.V) :
    Set.BijOn (avg hG N D.U) (fixedVectors N.representation D.V : Set N)
      (fixedVectors N.representation D.U : Set N) := by
  refine ⟨fun _ _ g => avg_fixed hG N D.U g.property _,?_,?_⟩
  · intro x hx y hy eq
    by_contra h
    have kill : avg hG N D.U (x-y) = 0 := by rw [map_sub,eq,sub_self]
    have zero : fixedVectors N.representation D.U ≤ ⊥ := by
      apply test_opposite D hG prod N irr (sub_ne_zero.mpr h) (Submodule.sub_mem _ hx hy)
      intro l
      rw [avg_normalizer hG N D.U (D.normU l),kill,map_zero]
      exact Submodule.zero_mem _
    obtain ⟨v,n,fix⟩ := hu
    exact n ((Submodule.mem_bot κ).mp (zero fix))
  obtain ⟨v,n,fix⟩ := hv
  have le : fixedVectors N.representation D.U ≤
      (fixedVectors N.representation D.V).map (avg hG N D.U) := by
    apply test_opposite D hG prod N irr n fix
    intro l
    refine ⟨_,?_,rfl⟩
    rw [← avg_range hG]
    exact ⟨_,(avg_normalizer hG N D.V (D.normV l) v).trans
      (congrArg (N.representation (ι l)) (avg_id hG N D.V (fun g hg => fix ⟨g,hg⟩)))⟩
  exact fun _ hx => le hx

include prod irr in
include hG in
theorem res_iff :
    Nontrivial ((res D hG).obj N) ↔ Occurs N.representation D.U ∧ Occurs N.representation D.V := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := exists_ne (0 : (res D hG).obj N)
    have hn : v.val ≠ 0 := fun e => hv (Subtype.ext e)
    obtain ⟨x,hx,he⟩ := (res_image D hG N v.val).mp ⟨v,rfl⟩
    exact ⟨⟨_,hn,fun g => res_fixed D hG N v g.property⟩,⟨x,fun e => hn (by
      rw [← he,e,map_zero]; rfl),hx⟩⟩
  rintro ⟨hu,hv⟩
  have bij := opposite D hG prod N irr hu hv
  obtain ⟨x,hx,hfx⟩ := hu
  obtain ⟨y,hy,he⟩ := bij.surjOn hfx
  obtain ⟨v,ev⟩ := (res_image D hG N x).mpr ⟨y,hy,he⟩
  exact ⟨v,0,fun h => hx (ev.symm.trans (congrArg Subtype.val h))⟩

variable [IsTopologicalGroup L]
    [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

variable (hL : InvertibleProOrder κ L)
include prod irr hG hL in
theorem pure_iff_induced :
    Occurs N.representation D.U ∧ Occurs N.representation D.V ↔
      ∃ M : S κ L, M.IsIrreducible ∧ Nonempty ((ind D hG).obj M ≅ N) :=
  (res_iff D hG prod N irr).symm.trans (nontrivial_res_iff_ind D hG hL prod N irr)

end CuspidalInduction
