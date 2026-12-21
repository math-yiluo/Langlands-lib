import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Endoscopy.GeometricTransfer.Averaging

/-! # Equations on elliptic coordinates and their transposes -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram
open GeometricTransfer Module

universe u v w
variable (D : Diagram.{u,v,w})

/-- Embeddings of the same pair are kept separate, even within one elliptic datum. -/
inductive Occurrence : D.Plus → Type w
  | top (e : D.E) : Occurrence (D.top e)
  | levi (e : D.E) (r : D.Relevant e) : Occurrence (D.pair e r)

theorem occurrence_nonempty (cov : D.Covered) (i : D.Plus) : Nonempty (D.Occurrence i) := by
  rcases cov i with ⟨e, rfl⟩ | ⟨e, r, rfl⟩
  · exact ⟨.top e⟩
  · exact ⟨.levi e r⟩

instance finiteOccurrence [∀ e, Finite (D.Relevant e)] (i : D.Plus) :
    Finite (D.Occurrence i) := by
  let f : D.E ⊕ (Σ e, D.Relevant e) → Σ j, D.Occurrence j
    | .inl e => ⟨_, .top e⟩
    | .inr ⟨e,r⟩ => ⟨_, .levi e r⟩
  have h : Function.Surjective f := by
    rintro ⟨j, a⟩
    cases a with
    | top e => exact ⟨.inl e, rfl⟩
    | levi e r => exact ⟨.inr ⟨e,r⟩, rfl⟩
  have : Finite (Σ j, D.Occurrence j) := Finite.of_surjective f h
  exact Finite.of_injective (Sigma.mk i : D.Occurrence i → Σ j, D.Occurrence j)
    (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)

/-- Restriction from the elliptic coordinates along a specified occurrence. -/
def atPair {i : D.Plus} : D.Occurrence i → (D.Elliptic →ₗ[ℂ] (D.stable i).Q)
  | .top e => LinearMap.proj e
  | .levi e r => (D.restrict e r).comp (LinearMap.proj e)

def atIrrelevant (e : D.E) (r : D.Irrelevant e) :
    D.Elliptic →ₗ[ℂ] (D.auxiliary e r).Q :=
  (D.auxRestrict e r).comp (LinearMap.proj e)

theorem atPair_projection (x : D.simultaneous) {i : D.Plus} (a : D.Occurrence i) :
    D.atPair a (D.projection x) = x.val i := by
  cases a with
  | top e => rfl
  | levi e r => exact x.property.2.1 e r

/-- The three sorts of equations whose transposes give the relations of I.5.7. -/
inductive Equation : Type w
  | irrelevant (e : D.E) (r : D.Irrelevant e)
  | fixedPart (i : D.Plus) (a : D.Occurrence i)
  | common (i : D.Plus) (a b : D.Occurrence i)

instance finiteEquation [∀ e, Finite (D.Irrelevant e)] [∀ i, Finite (D.Occurrence i)] :
    Finite D.Equation := by
  let f : (Σ e, D.Irrelevant e) ⊕ (Σ i, D.Occurrence i) ⊕
      (Σ i, D.Occurrence i × D.Occurrence i) → D.Equation
    | .inl ⟨e,r⟩ => .irrelevant e r
    | .inr (.inl ⟨i,a⟩) => .fixedPart i a
    | .inr (.inr ⟨i,a,b⟩) => .common i a b
  apply Finite.of_surjective f
  intro k
  cases k with
  | irrelevant e r => exact ⟨.inl ⟨e,r⟩, rfl⟩
  | fixedPart i a => exact ⟨.inr (.inl ⟨i,a⟩), rfl⟩
  | common i a b => exact ⟨.inr (.inr ⟨i,a,b⟩), rfl⟩

def equationTests : D.Equation → Tests.{u,v}
  | .irrelevant e r => D.auxiliary e r
  | .fixedPart i _ => D.stable i
  | .common i _ _ => D.stable i

variable [∀ i, Finite (D.aut i)]

def equationMap (k : D.Equation) : D.Elliptic →ₗ[ℂ] (D.equationTests k).Q :=
  match k with
  | .irrelevant e r => D.atIrrelevant e r
  | .fixedPart i a => (residual (D.aut i)).comp (D.atPair a)
  | .common i a b => (average (D.aut i)).comp (D.atPair a - D.atPair b)

theorem equation_projection (x : D.simultaneous) (k : D.Equation) :
    D.equationMap k (D.projection x) = 0 := by
  cases k with
  | irrelevant e r => exact x.property.2.2 e r
  | fixedPart i a =>
    change residual (D.aut i) (D.atPair a (D.projection x)) = 0
    rw [D.atPair_projection, residual_apply, average_eq_self _ (x.property.1 i), sub_self]
  | common i a b =>
    change average (D.aut i) (D.atPair a (D.projection x) - D.atPair b (D.projection x)) = 0
    rw [D.atPair_projection, D.atPair_projection, sub_self, map_zero]

theorem projected_iff_equations (cov : D.Covered) (y : D.Elliptic) :
    y ∈ D.projected ↔ ∀ k, D.equationMap k y = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact D.equation_projection x
  intro h
  let pick (i : D.Plus) := Classical.choice (D.occurrence_nonempty cov i)
  let x : D.Extended := fun i => average (D.aut i) (D.atPair (pick i) y)
  have hx (i : D.Plus) (a : D.Occurrence i) : D.atPair a y = x i := by
    have ht : D.atPair a y - average (D.aut i) (D.atPair a y) = 0 := h (.fixedPart i a)
    have he : average (D.aut i) (D.atPair a y - D.atPair (pick i) y) = 0 :=
      h (.common i a (pick i))
    rw [map_sub, sub_eq_zero] at he
    exact (sub_eq_zero.mp ht).trans he
  have ht (e : D.E) : x (D.top e) = y e := (hx _ (.top e)).symm
  have hm : x ∈ D.simultaneous := by
    refine ⟨fun i g hg => average_fixed (D.aut i) g hg _, ?_, ?_⟩
    · intro e r
      rw [ht]
      exact hx _ (.levi e r)
    · intro e r
      rw [ht]
      exact h (.irrelevant e r)
  exact ⟨⟨x, hm⟩, funext ht⟩

variable (W : ∀ i, Submodule ℂ (Dual ℂ (D.stable i).Q))
    (U : ∀ e r, Submodule ℂ (Dual ℂ (D.auxiliary e r).Q))

/-- Sum of the three families (3), (4), (5) on elliptic test tuples. -/
def relations : Submodule ℂ (Dual ℂ D.Elliptic) :=
  (⨆ e, ⨆ r, (U e r).map (D.atIrrelevant e r).dualMap) ⊔
  (⨆ i, ⨆ a : D.Occurrence i, (nonInvariant (D.aut i) (W i)).map (D.atPair a).dualMap) ⊔
  (⨆ i, ⨆ a : D.Occurrence i, ⨆ b : D.Occurrence i,
    (invariant (D.aut i) (W i)).map (D.atPair a - D.atPair b).dualMap)

def equationForms (k : D.Equation) : Submodule ℂ (Dual ℂ (D.equationTests k).Q) :=
  match k with
  | .irrelevant e r => U e r
  | .fixedPart i _ => W i
  | .common i _ _ => W i

theorem relations_eq_iSup :
    D.relations W U = ⨆ k, (D.equationForms W U k).map (D.equationMap k).dualMap := by
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) ?_
  · exact iSup_le fun e => iSup_le fun r => le_iSup
      (fun k => (D.equationForms W U k).map (D.equationMap k).dualMap) (.irrelevant e r)
  · refine iSup_le fun i => iSup_le fun a => ?_
    rw [nonInvariant, ← Submodule.map_comp]
    exact le_iSup (fun k => (D.equationForms W U k).map (D.equationMap k).dualMap) (.fixedPart i a)
  · refine iSup_le fun i => iSup_le fun a => iSup_le fun b => ?_
    rw [invariant, ← Submodule.map_comp]
    exact le_iSup (fun k => (D.equationForms W U k).map (D.equationMap k).dualMap) (.common i a b)
  · apply iSup_le
    intro k
    unfold relations
    cases k with
    | irrelevant e r =>
      exact le_sup_of_le_left (le_sup_of_le_left (le_iSup_of_le e (le_iSup_of_le r le_rfl)))
    | fixedPart i a =>
      refine le_sup_of_le_left (le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le a ?_)))
      rw [nonInvariant, ← Submodule.map_comp]
      exact le_rfl
    | common i a b =>
      refine le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le a (le_iSup_of_le b ?_)))
      rw [invariant, ← Submodule.map_comp]
      exact le_rfl

omit [∀ i, Finite (D.aut i)] in
theorem difference_induction {i : D.Plus} (a b : D.Occurrence i) (δ : Dual ℂ (D.stable i).Q) :
    (D.atPair a - D.atPair b).dualMap δ = (D.atPair a).dualMap δ - (D.atPair b).dualMap δ :=
  LinearMap.ext fun x => map_sub δ (D.atPair a x) (D.atPair b x)

/-- The kernel inclusion only needs that transfer takes values in the simultaneous image. -/
theorem relations_le_ker {L : D.source.Q →ₗ[ℂ] D.Elliptic}
    (h : LinearMap.range L ≤ D.projected) : D.relations W U ≤ LinearMap.ker L.dualMap := by
  rw [D.relations_eq_iSup]
  refine iSup_le fun k => ?_
  rintro _ ⟨δ, _, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := h (LinearMap.mem_range_self L x)
  change δ (D.equationMap k (L x)) = 0
  rw [← hy, D.equation_projection, map_zero]

end Langlands.Endoscopy.SimultaneousTransfer.Diagram
