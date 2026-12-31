import Langlands.Representation.CuspidalInduction.SmallAgreement
import Langlands.Representation.CuspidalInduction.CoverIntersection
import Langlands.Representation.CuspidalInduction.UnionSection
import Langlands.Representation.CuspidalInduction.CoverStart
import Langlands.Representation.CuspidalInduction.RankZero

/-! Lemma A.3 for a strict filtration with the apartment generation formula.
All hypotheses needed from the building and the local covering theorem are explicit. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Cohomology
open scoped NNReal
variable {κ G E T V A : Type*} [Field κ] [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [AddCommGroup V] [Module κ V] [MulAction G T]
    {q : E →* G} {χ : q.ker →* κˣ} {π : Representation κ E V}
    {K : T → Subgroup G}

/-- On the standard apartment the middle subgroup is independent of the point.
The other generators are contracted into arbitrarily small neighborhoods of 1. -/
def GeneratedOn (K : T → Subgroup G) (chart : A → T) : Prop :=
  ∃ M : Subgroup G, ∀ a : A, M ≤ K (chart a) ∧
    K (chart a) ≤ M ⊔ Subgroup.closure {g | g ∈ K (chart a) ∧ Small g}

omit [MulAction G T] in
theorem generated_of_factors {I : Type*} (chart : A → T) (M : Subgroup G)
    (U : A → I → Subgroup G) (fac : ∀ a, K (chart a) = M ⊔ ⨆ i, U a i)
    (contract : ∀ a i, ∀ g ∈ U a i, Small g) : GeneratedOn K chart := by
  refine ⟨M,fun a => ⟨(fac a).symm ▸ le_sup_left,?_⟩⟩
  refine (fac a).le.trans (sup_le_sup_left ?_ M)
  refine iSup_le fun i g hg => Subgroup.subset_closure ⟨?_,contract a i g hg⟩
  rw [fac]
  exact le_sup_of_le_right (le_iSup (U a) i) hg

variable [IsTopologicalGroup G] [T2Space G] [IsTopologicalGroup E] [T2Space E]
    {p : ℕ}

theorem unique_at (ext : Extension q) (smooth : IsSmooth π) (irr : π.IsIrreducible)
    (gen : Genuine χ π) (hp : (p : κ) ≠ 0)
    (pro : ∀ x, IsProPSubgroup p (K x)) (op : ∀ x, IsOpen (K x : Set G))
    (conj : ∀ g : G, ∀ x, MovesGroup g (K x) (K (g • x)))
    (chart : A → T) (pair : ∀ x y : T, ∃ (g : G) (a b : A),
      x = g • chart a ∧ y = g • chart b)
    (generated : GeneratedOn K chart)
    {j k : SectionAt q K} (hj : Appears j π) (hk : Appears k π) : j = k := by
  obtain ⟨x,y,c⟩ := common_pair pro hp smooth irr gen conj hj hk
  obtain ⟨u,a,b,rfl,rfl⟩ := pair x y
  have ca := c.move ext.onto conj u⁻¹
  rw [inv_smul_smul,inv_smul_smul] at ca
  obtain ⟨M,hM⟩ := generated
  have agree (t : A) : K (chart t) ≤ agreement j k (chart t) := by
    apply (hM t).2.trans
    refine sup_le (fun g hg => ca.contains _ ((hM a).1 hg) ((hM b).1 hg) ((hM t).1 hg))
      ((Subgroup.closure_le _).mpr ?_)
    rintro g ⟨hg,sm⟩
    let z : K (chart t) := ⟨g,hg⟩
    exact (mem_agreement z).mpr (small_agree ext j k (op _) (op _) z z rfl sm)
  apply SectionAt.ext
  intro z
  obtain ⟨g,t,_,rfl,_⟩ := pair z z
  have localEq : Common j k (chart t) (chart t) := by
    intro v w e
    have ve : v = w := Subtype.ext e
    subst w
    exact (mem_agreement v).mp (agree t v.property)
  intro d hd
  exact (mem_agreement (j := j) (k := k) (x := g • chart t) ⟨d,hd⟩).mpr
    (localEq.move ext.onto conj g ⟨d,hd⟩ ⟨d,hd⟩ rfl)

variable [TopologicalSpace T] (D : DepthGeometry G T)

def splittingLevels (q : E →* G) (π : Representation κ E V) : Set ℝ≥0 :=
  {s | ∃ j : SectionAt q (fun x => D.K x s), Appears j π}

theorem splitting_depth [Nonempty T] (ext : Extension q) (smooth : IsSmooth π)
    (irr : π.IsIrreducible) (gen : Genuine χ π) (hp : (p : κ) ≠ 0)
    (pro : ∀ x s, IsProPSubgroup p (D.K x s))
    {B : Subgroup G} (hB : IsOpen (B : Set G)) (localLift : SectionAt q (conjugates B))
    (chart : A → T) (pair : ∀ x y : T, ∃ (g : G) (a b : A),
      x = g • chart a ∧ y = g • chart b)
    (generated : ∀ s, GeneratedOn (fun x => D.K x s) chart) :
    IsLeast (splittingLevels D q π) (sInf (splittingLevels D q π)) ∧
    (∀ s : ℝ≥0, ∀ j k : SectionAt q (fun x => D.K x s),
      Appears j π → Appears k π → j = k) ∧
    ∃! j : SectionAt q (fun x => D.K x (sInf (splittingLevels D q π))), Appears j π := by
  let _ := irreducible_nontrivial irr
  have he : splittingLevels D q π = levels D q π := by
    ext s
    exact ⟨fun ⟨j,x,hx⟩ => ⟨x,j,hx⟩,fun ⟨x,j,hx⟩ => ⟨j,x,hx⟩⟩
  have hm : IsLeast (splittingLevels D q π) (sInf (splittingLevels D q π)) := by
    rw [he]
    exact least_of_local D smooth ext.onto hB localLift
  have unique (s : ℝ≥0) {j k : SectionAt q (fun x => D.K x s)} :
      Appears j π → Appears k π → j = k :=
    unique_at ext smooth irr gen hp (fun x => pro x s) (fun x => D.isOpen x s)
      (fun g x => D.conj g x s) chart pair (generated s)
  obtain ⟨j,hj⟩ := hm.1
  exact ⟨hm,fun s j k => unique s (j := j) (k := k), j,hj,fun _ hk => unique _ hk hj⟩

end CuspidalInduction.Cover
