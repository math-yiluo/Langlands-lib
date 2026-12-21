import Langlands.Endoscopy.SimultaneousTransfer.SourceNeighborhood
import Langlands.Endoscopy.SimultaneousTransfer.LeviTowers
import Langlands.Endoscopy.SimultaneousTransfer.WeylAction

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

namespace LeviTowers
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj PointInstances
variable {Z} (A : Z.LeviTowers) (p : Z.Proper) (coh : Z.X.D.Coherent)
  {N : Subgroup (rationalPoints Z.X.G)} (B : ∀ n : N, (Z.sourceLevi p).Normalizer n.val)
  (h : A.weyl p ≤ (SourceLevi.Normalizer.representation coh B).range)

include h in
/-- The orbital action condition in the source incidence criterion follows
from the action of a normalizing subgroup on tests. -/
theorem normalizes_of_range : A.normalizes p := by
  intro a ha q
  obtain ⟨n, rfl⟩ := h ha
  refine ⟨(B n).row q, n.val⁻¹, ?_, ?_⟩
  · rw [← (B n).ambient, ← TwistedSpace.conj_mul, mul_inv_cancel, twistedSpace_conj_one]
  · intro x
    rw [map_inv, inv_inv]
    exact (B n).eval coh q x

include h in
theorem constant_mem_fixed (d : DescentLaws.{u}) (x : Z.X.tests.Q) :
    (Z.sourceLevi p).constant d x ∈ A.fixed p := by
  intro a ha
  obtain ⟨n, rfl⟩ := h ha
  exact (B n).constant coh d x

/-- Take the actual images of the twisted rational Weyl groups as operators. -/
def withWeyl : Z.LeviTowers :=
  { A with weyl := fun r => ((Z.sourceLevi r).weylAction coh).range }

theorem normalizes_withWeyl : (A.withWeyl coh).normalizes p := by
  apply (A.withWeyl coh).normalizes_of_range p coh (Z.sourceLevi p).normalizerChart
  exact ((Z.sourceLevi p).weylAction_range coh).le

variable (d : DescentLaws.{u})

/-- A common regular row not meeting any of the further rational Levis. -/
def interior (q : (Z.sourceLevi p).L.regular) : Prop :=
  ∀ k (s : (A.embedding p k).L.regular) (m : rationalPoints (Z.M p).G),
    (rationalTwist (Z.M p).α).conj m q.val.val ≠ ((A.embedding p k).L.ambient s).val

/-- The two geometric incidence requirements on the interior rows. -/
structure Separated : Prop where
  same : ∀ q, A.interior p q → ∀ s g,
    (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val =
      ((Z.sourceLevi p).L.ambient s).val → g ∈ (Z.sourceLevi p).rationalNormalizer
  other : ∀ q, A.interior p q → ∀ r, (A.degree p < A.degree r ∨
      r ∈ A.reps ∧ A.degree r = A.degree p ∧ r ≠ p) → ∀ (s : (Z.sourceLevi r).L.regular) g,
    (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient q).val ≠
      ((Z.sourceLevi r).L.ambient s).val

variable (a : ((A.withWeyl coh).grading d).cusp p)

theorem fixed_eval (q : (Z.sourceLevi p).L.regular) (n : (Z.sourceLevi p).rationalNormalizer) :
    (Z.M p).tests.eval q.val a.val = (Z.X.D.ω n.val : ℂ) *
      (Z.M p).tests.eval (((Z.sourceLevi p).normalizerChart n).row q).val a.val := by
  let L := Z.sourceLevi p
  have hf : a.val ∈ (A.withWeyl coh).fixed p := a.property.2
  have ha : (L.normalizerChart n).act coh a.val = a.val :=
    hf _ ⟨QuotientGroup.mk n, rfl⟩
  exact (congrArg ((Z.M p).tests.eval q.val) ha).symm.trans
    ((L.normalizerChart n).eval coh q a.val)

theorem interior_of_ne (q : (Z.sourceLevi p).L.regular)
    (ne : (Z.M p).tests.eval q.val a.val ≠ 0) : A.interior p q := by
  intro k s m he
  let L := Z.sourceLevi p
  let n : L.rationalNormalizer := ⟨L.L.chart.i m, L.levi_mem m⟩
  have hr : ((L.normalizerChart n).row q).val = (A.embedding p k).L.ambient s := by
    apply Subtype.ext
    apply L.L.j_injective
    rw [← he, L.L.j_conj]
    exact ((L.normalizerChart n).ambient q).symm
  have hz : (A.embedding p k).constant d a.val = 0 := (Submodule.mem_iInf _).mp a.property.1 k
  apply ne
  rw [A.fixed_eval p coh d a q n, hr, ← (A.embedding p k).eval d, hz, map_zero, mul_zero]

variable (sep : A.Separated p)

include sep in
private theorem prescribed_conj_of_ne (i j : ((A.withWeyl coh).grading d).SourceIndex p)
    (g : rationalPoints Z.X.G)
    (hg : (rationalTwist Z.X.α).conj g (((A.withWeyl coh).grading d).point p i).val =
      (((A.withWeyl coh).grading d).point p j).val)
    (ne : ((A.withWeyl coh).grading d).prescribed p a i ≠ 0) :
    ((A.withWeyl coh).grading d).prescribed p a j =
      ((Z.X.D.ω g)⁻¹ : ℂˣ).val * ((A.withWeyl coh).grading d).prescribed p a i := by
  rcases i with q | i
  · have hi := A.interior_of_ne p coh d a q ne
    rcases j with s | ⟨r, s⟩
    · let n : (Z.sourceLevi p).rationalNormalizer := ⟨g, sep.same q hi s g hg⟩
      have hr : (((Z.sourceLevi p).normalizerChart n).row q).val = s.val := by
        apply Subtype.ext
        apply (Z.sourceLevi p).L.j_injective
        exact (((Z.sourceLevi p).normalizerChart n).ambient q).symm.trans hg
      change (Z.M p).tests.eval s.val a.val = _ * (Z.M p).tests.eval q.val a.val
      rw [A.fixed_eval p coh d a q n, hr, ← mul_assoc, ← Units.val_mul]
      change _ = (↑((Z.X.D.ω g)⁻¹ * Z.X.D.ω g) : ℂ) * _
      rw [inv_mul_cancel, Units.val_one, one_mul]
    · exact (sep.other q hi r.val r.property s g hg).elim
  · exact (ne rfl).elim

include sep in
/-- Cuspidality and Weyl invariance imply the full ambient character law on
all prescribed rows, including overlaps with zero prescriptions. -/
theorem prescribed_conj (i j : ((A.withWeyl coh).grading d).SourceIndex p)
    (g : rationalPoints Z.X.G)
    (hg : (rationalTwist Z.X.α).conj g (((A.withWeyl coh).grading d).point p i).val =
      (((A.withWeyl coh).grading d).point p j).val) :
    ((A.withWeyl coh).grading d).prescribed p a j =
      ((Z.X.D.ω g)⁻¹ : ℂˣ).val * ((A.withWeyl coh).grading d).prescribed p a i := by
  let B := (A.withWeyl coh).grading d
  by_cases hi : B.prescribed p a i = 0
  · rw [hi, mul_zero]
    by_contra hj
    have h := A.prescribed_conj_of_ne p coh d a sep j i g⁻¹ (by
      rw [← hg, ParabolicChart.conj_inv_conj]) hj
    exact (mul_ne_zero (Units.ne_zero _) hj) (h.symm.trans hi)
  · exact A.prescribed_conj_of_ne p coh d a sep i j g hg hi

end LeviTowers
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
