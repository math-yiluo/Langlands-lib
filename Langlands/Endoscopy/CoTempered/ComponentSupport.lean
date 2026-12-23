import Langlands.Endoscopy.CoTempered.ComponentGrades
import Langlands.Endoscopy.CoTempered.ComponentPairs
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # Support filtrations and the unsigned action on a stable Aubert term -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Langlands.Aubert.Twisted Langlands.Aubert.General
open Jacquet.Localization
universe g i v w u r

namespace Support
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι)
    (A : SmoothRep.{0,g,max g v} ℂ G) (s : Finset ι)

local notation "R" => SmoothRep.restrictSubgroup H A

/-- The representation in which to take support spaces, before coinvariants. -/
abbrev source : Rep.{max g v} ℂ (C.P s) := Rep.of ((R).representation.comp (C.P s).subtype)

/-- Coefficient of the induction in the actual Aubert term. -/
abbrev coeff : Rep.{max g v} ℂ (C.P s) :=
  Rep.of (Complex.coefficientRepresentation C.P C.M C.U C.dec C.closed R s)

/-- The two modulus factors cancel in this composite. -/
def projection : (source C A s).ρ.IntertwiningMap (coeff C A s).ρ where
  toLinearMap := mk (R).representation (C.U s) 1
  isIntertwining' p := by
    have he : (coeff C A s).ρ = Aubert.SubgroupTransition.inducing (C.P s) (C.U s)
        (C.dec s).le_normalizer (R).representation :=
      inducingRepresentation_jacquet_eq (C.dec s) (C.closed s) (C.unimod s) R
    rw [he]
    rfl

theorem projection_surjective : Function.Surjective (projection C A s) :=
  mk_surjective (R).representation (C.U s) 1

theorem coeff_smooth : IsSmooth (coeff C A s).ρ :=
  isSmooth_of_surjective (projection C A s) (projection_surjective C A s)
    (isSmooth_comp (C.P s).subtype continuous_subtype_val (R).isSmooth)

/-- Take the Jacquet image of an invariant support space. -/
def image (S : Subrepresentation (source C A s).ρ) : Subrepresentation (coeff C A s).ρ where
  toSubmodule := S.toSubmodule.map (projection C A s).toLinearMap
  apply_mem_toSubmodule p y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨(source C A s).ρ p x, S.apply_mem_toSubmodule p hx,
      Representation.IntertwiningMap.isIntertwining _ _ (projection C A s) p x⟩

variable {n : ℕ} (t : ObjectRepFiltration (source C A s) n)

/-- The filtration of the inducing coefficient by Jacquet images. -/
def filtration : ObjectRepFiltration (coeff C A s) n :=
  ObjectRepFiltration.ofSubrepresentations (fun j => image C A s (t.subrepresentation j))
    (fun _ _ h => Submodule.map_mono (t.monotone_subrepresentation h))
    (by
      rw [t.subrepresentation_zero]
      apply Subrepresentation.toSubmodule_injective
      exact Submodule.map_bot _)
    (by
      rw [t.subrepresentation_last]
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr (projection_surjective C A s)))

variable (hs : s.map C.action.a.toEmbedding = s)
    (ht : ∀ j x, x ∈ t.subrepresentation j → A.representation D.ε x ∈ t.subrepresentation j)

/-- The unsigned outside action on the coefficient. -/
abbrev op : Module.End ℂ (coeff C A s) :=
  valueMap C.action R R (A.representation D.ε) (C.component A) hs

theorem op_image {S U : Subrepresentation (source C A s).ρ}
    (h : ∀ x, x ∈ S → A.representation D.ε x ∈ U) (y) (hy : y ∈ image C A s S) :
    op C A s hs y ∈ image C A s U := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨A.representation D.ε x, h x hx, rfl⟩

include ht in
theorem preserves (j) (x) (hx : x ∈ (filtration C A s t).subrepresentation j) :
    op C A s hs x ∈ (filtration C A s t).subrepresentation j :=
  op_image C A s hs (ht j) x hx

/-- An exchanged pair of support spaces before taking coinvariants. -/
def Pair (j : Fin n) : Prop :=
  ∃ S U : Subrepresentation (source C A s).ρ,
    S.toSubmodule ⊓ U.toSubmodule = (t.subrepresentation j.castSucc).toSubmodule ∧
    S.toSubmodule ⊔ U.toSubmodule = (t.subrepresentation j.succ).toSubmodule ∧
    (∀ x, x ∈ S → A.representation D.ε x ∈ U) ∧ (∀ x, x ∈ U → A.representation D.ε x ∈ S)

/-- Exchange on supports gives exchange on the actual coefficient grade. -/
theorem exchanged (hU : IsLimitOfCompactSubgroups (C.U s)) (j : Fin n) (h : Pair C A s t j) :
    Exchanged ((filtration C A s t).gradedRepresentation j)
      ((filtration C A s t).gradedEndomorphism (op C A s hs) (preserves C A s t hs ht) j) := by
  obtain ⟨X, Y, hlo, hhi, hxy, hyx⟩ := h
  refine Exchanged.of_step (filtration C A s t) _ _ j
    (image C A s X).toSubmodule (image C A s Y).toSubmodule ?_ ?_
    (fun p _ hx => (image C A s X).apply_mem_toSubmodule p hx)
    (fun p _ hy => (image C A s Y).apply_mem_toSubmodule p hy)
    (op_image C A s hs hxy) (op_image C A s hs hyx)
  · refine (jacquet_map_inf (R).representation (R).isSmooth (C.U s) hU X.toSubmodule Y.toSubmodule
      (fun u _ hx => X.apply_mem_toSubmodule ⟨u, (C.dec s).unipotent_le u.property⟩ hx)
      (fun u _ hy => Y.apply_mem_toSubmodule ⟨u, (C.dec s).unipotent_le u.property⟩ hy)).symm.trans ?_
    rw [hlo]
    rfl
  · change X.toSubmodule.map (projection C A s).toLinearMap ⊔
        Y.toSubmodule.map (projection C A s).toLinearMap = _
    rw [← Submodule.map_sup, hhi]
    rfl

open Induction

/-- A fixed grade has the required model if its induced representation
admits an identification respecting the operator on values. -/
def Fixed (j : Fin n) (F : Piece.{g,u} H) : Prop :=
  ∃ q : (smoothInduced (C.P s) ((filtration C A s t).gradedRepresentation j).ρ).Equiv F.obj.ρ,
    ∀ f k, (∀ x, eval (C.P s) _ k x =
      (filtration C A s t).gradedEndomorphism (op C A s hs) (preserves C A s t hs ht) j
        (eval (C.P s) _ f (C.action.θ.symm x))) → q k = F.op (q f)

/-- Support conditions for a single stable term. Only the fixed cells
need models after Jacquet and induction. -/
def Models {α : Type w} (F : α → Piece.{g,u} H) : Prop :=
  ∃ (m : ℕ) (z : ObjectRepFiltration (source C A s) m)
    (hz : ∀ j x, x ∈ z.subrepresentation j → A.representation D.ε x ∈ z.subrepresentation j)
    (c : α ↪ Fin m),
    (∀ a, Fixed C A s z hs hz (c a) (F a)) ∧ ∀ j ∉ Set.range c, Pair C A s z j

set_option maxHeartbeats 1200000 in
theorem orbitFiltration [T2Space H] (hP : IsClosed (C.P s : Set H))
    (hU : IsLimitOfCompactSubgroups (C.U s)) {α : Type w} (F : α → Piece.{g,u} H)
    (h : Models C A s hs F) :
    OrbitFiltration (Rep.of (Complex.termRepresentation C.P C.M C.U C.dec C.closed R s))
      (termTransport C.dec C.closed C.action R R (A.representation D.ε) (C.component A) hs) F := by
  obtain ⟨m, z, hz, c, hfix, hex⟩ := h
  exact InducedGrades.orbitFiltration (C.P s) (filtration C A s z)
    (termTransport C.dec C.closed C.action R R (A.representation D.ε) (C.component A) hs)
    (op C A s hs) (preserves C A s z hs hz) C.action.θ.symm
    (termTransport_eval C.dec C.closed C.action R R (A.representation D.ε) (C.component A) hs)
    (compactOpenCofinal_of_nonarchimedean H) hP (coeff_smooth C A s) F c hfix
    (fun j hj => exchanged C A s z hs hz hU j (hex j hj))

end Support

open Langlands.Endoscopy.Classification Langlands.Group.RelativeWeylIndexing Classical

/-- Folded fixed models and paired support cells give the filtrations used
in the component Euler sum. -/
theorem filteredTerms_of_support {L : LocalGroup.{g}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} {ι : Type i} [Fintype ι] [LinearOrder ι]
    (C : IndexTwo.TerminalData D ι) {B : Type u} [Fintype B]
    (e : B ≃ {i // i ≤ C.action.a i}) (p : Finset ι)
    {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix B} (cs : CoxeterSystem N W)
    (A : SmoothRep.{0,g,max g v} ℂ L.X)
    (F : W → Finset B → Piece.{g,r} L.identity.toSubgroup)
    (hP : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))
    (h : ∀ s hs, Support.Models C A s hs
      (fun w : ↥(minimalReps cs (retained e p) (retained e s)) =>
        F w.val (simpleImage cs w.val (retained e s) ∩ retained e p))) :
    FilteredTerms C e p cs A F :=
  fun s hs => Support.orbitFiltration C A s hs (hP s) (hU s) _ (h s hs)

end Langlands.Endoscopy.CoTempered.ComponentEuler
