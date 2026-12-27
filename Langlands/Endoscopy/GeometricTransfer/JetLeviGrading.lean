import Langlands.Endoscopy.GeometricTransfer.JetRestriction
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage

/-! # The local Levi filtration from global grading and cuspidal germs -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.SimultaneousTransfer.Layers
open GeometricTransfer
universe u v w a b
variable {D : Diagram.{u,v,w}} (L : Layers D)

/-- The ambient elliptic data have degree zero. The proper grading starts at one. -/
def pairDegree (i : D.Plus) : ℕ := (L.label i).elim 0 (fun p => L.degree p + 1)

theorem pairDegree_top (e : D.E) : L.pairDegree (D.top e) = 0 := by
  rw [pairDegree, (L.top_iff _).mpr ⟨e, rfl⟩]
  rfl

theorem pairDegree_proper {i : D.Plus} {p : D.Proper} (h : L.label i = some p) :
    L.pairDegree i = L.degree p + 1 := by rw [pairDegree, h]; rfl

theorem pairDegree_pos (e : D.E) (r : D.Relevant e) : 0 < L.pairDegree (D.pair e r) := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (L.proper e r)
  rw [L.pairDegree_proper hp]
  exact Nat.succ_pos _

variable {T : D.source.Q →ₗ[ℂ] D.Elliptic} {V : D.source.Q →ₗ[ℂ] D.Extended}

/-- Extend a whole degree of invariant cuspidal terms to a global simultaneous family. -/
theorem extend_degree (hs : L.SourceGrading) (hl : L.ProperLifting) (hc : L.Comparison T V)
    (ht : ∀ e, L.stableCusp (D.top e) ≤ D.stableCuspidal e)
    (n : ℕ) (v : D.Extended) (hv : ∀ i, L.pairDegree i = n → v i ∈ L.stableCusp i ⊓ D.fixed i) :
    ∃ x : D.simultaneous, (∀ i, n < L.pairDegree i → x.val i = 0) ∧
      (∀ i, L.pairDegree i = n → x.val i = v i) := by
  cases n with
  | zero =>
    let x : D.Extended := fun i => if L.pairDegree i = 0 then v i else 0
    have hx (e : D.E) : x (D.top e) ∈ D.stableCuspidal e := by
      simpa only [x, L.pairDegree_top, ite_true] using ht e (hv _ (L.pairDegree_top e)).1
    have hz (i : D.Plus) (hi : 0 < L.pairDegree i) : x i = 0 := ite_eq_right hi.ne'
    refine ⟨⟨x, ?_, ?_, ?_⟩, hz, fun i hi => ite_eq_left hi⟩
    · intro i
      by_cases hi : L.pairDegree i = 0
      · rw [show x i = v i from ite_eq_left hi]
        exact (hv i hi).2
      · rw [hz i (Nat.pos_of_ne_zero hi)]
        exact (D.fixed i).zero_mem
    · intro e r
      rw [hz _ (L.pairDegree_pos e r)]
      exact (Submodule.mem_iInf _).mp (hx e).1 r
    · intro e r
      exact (Submodule.mem_iInf _).mp (hx e).2 r
  | succ n =>
    have lift (p : L.AtDegree n) : ∃ z : L.cusp p.val, ∀ i : L.Fiber p.val,
        L.transfer p.val i.val i.property z.val = v i.val := by
      apply hl p.val p.property.1 (fun i => v i.val)
      intro i
      apply hv
      rw [L.pairDegree_proper i.property, p.property.2]
    choose z hz using lift
    obtain ⟨x, hb, he⟩ := hs.lift n z
    refine ⟨⟨V x, hc.mem_simultaneous x⟩, ?_, ?_⟩
    · intro i hi
      change V x i = 0
      cases h : L.label i with
      | none =>
        obtain ⟨e, rfl⟩ := (L.top_iff i).mp h
        rw [L.pairDegree_top] at hi
        exact False.elim (Nat.not_lt_zero _ hi)
      | some p =>
        rw [L.pairDegree_proper h] at hi
        rw [hc.levi x p i h, hb p (Nat.lt_of_succ_lt_succ hi), map_zero]
    · intro i hi
      change V x i = v i
      cases h : L.label i with
      | none =>
        obtain ⟨e, rfl⟩ := (L.top_iff i).mp h
        rw [L.pairDegree_top] at hi
        exact False.elim (Nat.succ_ne_zero _ hi.symm)
      | some p =>
        rw [L.pairDegree_proper h] at hi
        let q : L.AtDegree n := ⟨p, L.representative p i h, Nat.succ.inj hi⟩
        rw [hc.levi x p i h, show D.constant p x = (z q).val from he q]
        exact hz q ⟨i, h⟩

variable (W : ∀ i, JetModel.{_,a,b} (D.stable i).Q)
  (U : ∀ e r, JetModel.{_,a,b} (D.auxiliary e r).Q)

/-- The two definitions of cuspidality on a localized stable test quotient,
together with incidence of the deeper restrictions at each occurrence. -/
structure CuspGerms where
  lower : D.Plus → Type w
  tests : ∀ i, lower i → Tests.{u,v}
  restrict : ∀ i k, (D.stable i).Q →ₗ[ℂ] (tests i k).Q
  null : ∀ i k, Submodule ℂ (tests i k).Q
  cusp : ∀ i, L.stableCusp i = ⨅ k, LinearMap.ker (restrict i k)
  top : ∀ e, L.stableCusp (D.top e) ≤ D.stableCuspidal e
  action : ∀ i (g : D.aut i), ∀ x ∈ L.stableCusp i, g.val x ∈ L.stableCusp i
  localized : ∀ i, L.stableCusp i ⊔ LinearMap.ker (W i).loc =
    ⨅ k, (null i k).comap (restrict i k)
  tower : ∀ i (a : D.Occurrence i) k,
    (∃ e r, ∀ y, (U e r).loc (D.atIrrelevant e r y) = 0 →
      restrict i k (D.atPair a y) ∈ null i k) ∨
    (∃ j, L.pairDegree i < L.pairDegree j ∧ ∃ b : D.Occurrence j, ∀ y,
      (W j).loc (D.atPair b y) = 0 → restrict i k (D.atPair a y) ∈ null i k)

namespace CuspGerms
variable {L W U} [∀ i, Finite (D.aut i)] (G : L.CuspGerms W U)

include G in
theorem leading (n : ℕ) (y : D.Elliptic) (hy : y ∈ D.localSolutions W U)
    (hn : y ∈ D.localStep W L.pairDegree (n + 1)) (i : D.Plus) (hi : L.pairDegree i = n)
    (a : D.Occurrence i) : (W i).loc (D.atPair a y) ∈ (L.stableCusp i).map (W i).loc := by
  have h : D.atPair a y ∈ L.stableCusp i ⊔ LinearMap.ker (W i).loc := by
    rw [G.localized, Submodule.mem_iInf]
    intro k
    rcases G.tower i a k with ⟨e, r, h⟩ | ⟨j, hj, b, h⟩
    · exact h y ((D.mem_localSolutions W U y).mp hy (.irrelevant e r))
    · rw [hi] at hj
      exact h y ((D.mem_localStep W L.pairDegree _ y).mp hn j hj b)
  obtain ⟨x, hx, z, hz, he⟩ := Submodule.mem_sup.mp h
  exact ⟨x, hx, by rw [← he, map_add, LinearMap.mem_ker.mp hz, add_zero]⟩

/-- Use the very same global Levi grading for the localized diagram. -/
def filtration (R : D.JetRestrictions W U) (hs : L.SourceGrading)
    (hl : L.ProperLifting) (hc : L.Comparison T V) : D.JetFiltration W U where
  degree := L.pairDegree
  cusp := L.stableCusp
  average_cusp i x hx := by
    let _ := Fintype.ofFinite (D.aut i)
    simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]
    exact (L.stableCusp i).smul_mem _ (Submodule.sum_mem _ fun g _ => G.action i g x hx)
  average_zero := R.average_zero
  leading := G.leading
  extend := L.extend_degree hs hl hc G.top

end CuspGerms
end Langlands.Endoscopy.SimultaneousTransfer.Layers
