import Langlands.Representation.CuspidalInduction.Purified
import Langlands.Representation.CuspidalInduction.Opposite
import Langlands.Representation.CuspidalInduction.Projector

/-!
The ordered-average return maps and evaluated purification.
For the notation see M. H. Weissman, Cuspidal representations of p-adic
groups are compactly induced, version 70, Lemma 4.7, and version 101,
Lemma 3.6.1, Definition 8.1.2 and equation (9.1).
-/

noncomputable section
open Langlands Langlands.SmoothRep Langlands.Compact
open Langlands.Parahoric.Coefficients CategoryTheory
open CuspidalInduction CuspidalInduction.Components CuspidalInduction.Small

namespace CuspidalInduction.ProjectorComparison

universe k u v w a d
variable {κ : Type k} [Field κ]

section Retraction
variable {G L : Type u} [Group G] [Group L] [TopologicalSpace G] [TopologicalSpace L]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
    {ι : L →* G} (D : Parahoric.Pair ι) (hG : InvertibleProOrder κ G)
    (hL : InvertibleProOrder κ L) (p : D.IsProduct) (N : S κ G) (P Q : Subgroup G)

-- The pure projection applied to a U-average lands in the image of the ordered product.
theorem pureAverage (w : N) :
    E D hG hL N p (avg hG N D.U w) ∈ SmallSpace hG N D.U D.V := by
  refine Components.test_map N hG ((E D hG hL N p).comp (avg hG N D.U)) _ ?_ w
  intro M hi f x
  rw [LinearMap.comp_apply, ← avg_natural hG D.U (hom f), ← Components.natural]
  by_cases a : Nontrivial ((res D hG).obj M)
  · rw [on_simple D hG hL p M hi a]
    obtain ⟨hu,hv⟩ := (res_iff D hG p M hi).mp a
    have fix : avg hG M D.U x ∈ fixedVectors M.representation D.U :=
      fun g => avg_fixed hG M D.U g.property _
    obtain ⟨y,hy,e⟩ := (opposite D hG p M hi hu hv).surjOn fix
    refine ⟨hom f y, ?_⟩
    change avg hG N D.U (avg hG N D.V (hom f y)) = _
    rw [← avg_natural hG D.V (hom f), ← avg_natural hG D.U (hom f),
        avg_id hG M D.V (fun g hg => hy ⟨g,hg⟩), e]
  · rw [kills D hG hL p M (not_nontrivial_iff_subsingleton.mp a), map_zero]
    exact Submodule.zero_mem _

/-- The return map in v101, Lemma 3.6.1. Its value in the large module is c_K e_U w. -/
def beta101 (w : SmallSpace hG N P Q) : (res D hG).obj N :=
  ⟨E D hG hL N p (avg hG N D.U w.val), pureAverage D hG hL p N w.val⟩

/-- The v70 return map is T times the v101 return map on the restriction space. -/
theorem compareBeta (w : SmallSpace hG N P Q) :
    hom ((resOp D hG).app N) (beta101 D hG hL p N P Q w) = beta D hG N P Q w := by
  apply Subtype.ext
  change avg hG N D.U (avg hG N D.V
    (hom (proj D hG hL N p) (avg hG N D.U w.val))) =
    avg hG N D.U (avg hG N D.V (avg hG N D.U w.val))
  rw [← avg_natural hG D.V (hom (proj D hG hL N p)),
      ← avg_natural hG D.U (hom (proj D hG hL N p))]
  exact fix_ordered D hG hL p N _

/-- The two normalized left inverses coincide pointwise. -/
theorem sameRetraction (w : SmallSpace hG N P Q) :
    retraction D hG N P Q p w =
      Small.inv D hG N p (beta101 D hG hL p N P Q w) := by
  change Small.inv D hG N p (Small.inv D hG N p (beta D hG N P Q w)) = _
  rw [← compareBeta D hG hL p N P Q w, Small.left D hG N p]

theorem split101 (hp : P ≤ D.U) (hq : Q ≤ D.V) :
    Function.LeftInverse
      (fun w => Small.inv D hG N p (beta101 D hG hL p N P Q w))
      (Small.alpha D hG N P Q hq) := by
  intro x
  exact (sameRetraction D hG hL p N P Q _).symm.trans (Small.split D hG N P Q p hp hq x)

/-- The composition in v101 is the first power of T on the image. -/
theorem onePower (hp : P ≤ D.U) (hq : Q ≤ D.V) (x : (res D hG).obj N) :
    beta101 D hG hL p N P Q (Small.alpha D hG N P Q hq x) =
      hom ((resOp D hG).app N) x := by
  apply resOp_injective D hG p N
  rw [compareBeta, Small.square D hG N P Q hp hq]

end Retraction

section Evaluation
open scoped NNReal
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}
    {X : Type a} {I : Type d} {b s : ℝ≥0} (A : CutStep π T X I b)

/-- Evaluated form of v101 Definition 8.1.2 for an actual simple submodule. -/
theorem twoTests (hs : s < b) (x : T)
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (hi : IsAtom M) :
    M.toSubmodule ≤ (A.purified hs x).range ↔
      ∃ i : A.incident x, (∃ v ∈ M, A.R (A.top i.val) v ≠ 0) ∧
        ∃ w ∈ M, (A.pair x s i.val).U.avg ((A.pair x s i.val).Q.avg w) ≠ 0 := by
  let _ := A.kc x s
  exact (A.layer x hs).selection (A.units x s) A.smooth M hi

/-- Equation (9.1) in the intersection presentation. -/
theorem evaluatedSum (hs : s < b) (x : T) :
    (A.purified hs x).range =
      ⨆ i : A.incident x, (A.R (A.top i.val)).range ⊓ (A.pair x s i.val).space := by
  rw [A.image_new hs x, A.value_eq x hs]
  exact iSup_congr fun i => (A.layer x hs).term_eq i

omit [T2Space G] [TotallyDisconnectedSpace G] in
/-- In a simple module in the ambient representation, one hit by the
old projector is equivalent to its acting as the identity on the module. -/
theorem incidence (hs : s < b) (x : T)
    (M : Subrepresentation (π.comp (A.K x s).subtype)) (hi : IsAtom M)
    (i : A.incident x) :
    (∃ v ∈ M, A.R (A.top i.val) v ≠ 0) ↔
      ∀ v ∈ M, A.R (A.top i.val) v = v := by
  let _ := A.kc x s
  let _ : IsSemisimpleModule (MonoidAlgebra κ (A.K x s))
      (_root_.Representation.asModule (π.comp (A.K x s).subtype)) :=
    SmoothMaschke.isSemisimpleModule (A.units x s) _ (Factors.restricted _ A.smooth).isSmooth
  have h : Central (π.comp (A.K x s).subtype) (A.R (A.top i.val)) :=
    (A.layer x hs).central i
  rw [← h.detects hi]
  exact ⟨fun sub _ hv => h.fixes (sub hv), fun all y hy => ⟨y,all y hy⟩⟩

/-- These two tests determine the evaluated endomorphism of the given module. -/
theorem uniqueEvaluation (hs : s < b) (x : T) (B : Module.End κ V)
    (central : Central (π.comp (A.K x s).subtype) B)
    (testB : ∀ M : Subrepresentation (π.comp (A.K x s).subtype), IsAtom M →
      (M.toSubmodule ≤ B.range ↔
        ∃ i : A.incident x, (∀ v ∈ M, A.R (A.top i.val) v = v) ∧
          ∃ w ∈ M, (A.pair x s i.val).U.avg ((A.pair x s i.val).Q.avg w) ≠ 0)) :
    B = A.purified hs x := by
  let H := A.K x s
  let _ : CompactSpace H := A.kc x s
  let _ : IsSemisimpleModule (MonoidAlgebra κ H)
      (_root_.Representation.asModule (π.comp H.subtype)) :=
    SmoothMaschke.isSemisimpleModule (A.units x s) _ (Factors.restricted H A.smooth).isSmooth
  let atoms := {M : Subrepresentation (π.comp H.subtype) | IsAtom M}
  have span : sSup atoms = ⊤ :=
    Components.span_atoms (Factors.restricted H A.smooth) (A.units x s)
  have h := A.central_new hs x
  have eq : (sSup atoms).toSubmodule ≤ LinearMap.eqLocus B (A.purified hs x) := by
    rw [Langlands.Subrepresentation.toSubmodule_sSup]
    refine iSup₂_le fun M hM y hy => ?_
    have hi : IsAtom M := hM
    have agree : M.toSubmodule ≤ B.range ↔ M.toSubmodule ≤ (A.purified hs x).range := by
      rw [testB M hi, twoTests A hs x M hi]
      exact exists_congr fun i => and_congr (incidence A hs x M hi i).symm Iff.rfl
    change B y = A.purified hs x y
    by_cases kept : M.toSubmodule ≤ B.range
    · exact (central.fixes (kept hy)).trans (h.fixes ((agree.mp kept) hy)).symm
    have f : B y = 0 := by_contra fun n => kept ((central.detects hi).mpr ⟨y,hy,n⟩)
    have g : A.purified hs x y = 0 :=
      by_contra fun n => kept (agree.mpr ((h.detects hi).mpr ⟨y,hy,n⟩))
    exact f.trans g.symm
  rw [span] at eq
  exact LinearMap.ext fun _ => eq Submodule.mem_top

end Evaluation
end CuspidalInduction.ProjectorComparison
