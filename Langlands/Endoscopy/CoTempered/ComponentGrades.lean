import Langlands.Endoscopy.CoTempered.ComponentFiltration
import Langlands.Representation.Filtration.SelectedWeights
import Langlands.Representation.Filtration.SubsingletonProof
import Langlands.Representation.Induction.SurjectivityProof
import Langlands.Representation.Smooth.Admissibility.Extension
import Langlands.Representation.Smooth.Transfer.SubquotientProof

/-! # Graded operators under smooth induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler
open Induction
universe g v u w

namespace InducedGrades
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Subgroup G) {A : Rep.{v} ℂ P} {n : ℕ} (s : ObjectRepFiltration A n)

/-- Impose the step condition on every value of the function. -/
def step (i : Fin (n + 1)) : Subrepresentation (smoothInduced P A.ρ) where
  toSubmodule := {
    carrier := {f | ∀ x, eval P A.ρ f x ∈ s.subrepresentation i}
    zero_mem' := fun _ => (s.subrepresentation i).toSubmodule.zero_mem
    add_mem' := fun hf hk x => (s.subrepresentation i).toSubmodule.add_mem (hf x) (hk x)
    smul_mem' := fun c _ hf x => (s.subrepresentation i).toSubmodule.smul_mem c (hf x) }
  apply_mem_toSubmodule g _ hf x := hf (x * g)

/-- Induction of a filtration in the function model. -/
def filtration : ObjectRepFiltration (Rep.of (smoothInduced P A.ρ)) n :=
  ObjectRepFiltration.ofSubrepresentations (step P s)
    (fun _ _ hij _ hf x => s.monotone_subrepresentation hij (hf x))
    (by
      apply Subrepresentation.toSubmodule_injective
      apply le_antisymm _ bot_le
      intro f hf
      apply (Submodule.mem_bot ℂ).mpr
      refine Subtype.ext (Subtype.ext (funext fun x => ?_))
      have hx : eval P A.ρ f x ∈ s.subrepresentation 0 := hf x
      rw [s.subrepresentation_zero] at hx
      exact (Submodule.mem_bot ℂ).mp hx)
    (by
      apply Subrepresentation.toSubmodule_injective
      apply le_antisymm le_top
      intro f _ x
      change eval P A.ρ f x ∈ s.subrepresentation (Fin.last n)
      rw [s.subrepresentation_last]
      exact Submodule.mem_top)

/-- Regard a section of a step as taking values in that step. -/
def sectionOfStep (i : Fin (n + 1)) (f : (filtration P s).subrepresentation i) :
    SmoothFunctions P (s.subrepresentation i).toRepresentation :=
  let h := smoothInduced_smooth P A.ρ f.val
  smoothFunctionOf P _ (fun x => ⟨eval P A.ρ f.val x, f.property x⟩)
    (fun p x => Subtype.ext (eval_covariant P A.ρ f.val p x)) h.choose
    (fun k x => Subtype.ext (eval_mul_of_mem_fixedVectors P A.ρ _ h.choose_spec k x))

/-- Project the values of a section at the upper step into the graded quotient. -/
def project (i : Fin n) :
    ((filtration P s).subrepresentation i.succ).toRepresentation.IntertwiningMap
      (smoothInduced P (s.gradedRepresentation i).ρ) where
  toLinearMap := {
    toFun f := smoothInducedMap P (s.gradedProjection i).hom (sectionOfStep P s i.succ f)
    map_add' f k := by
      refine Subtype.ext (Subtype.ext (funext fun x => ?_))
      exact map_add (s.gradedProjection i).hom (eval P _ (sectionOfStep P s i.succ f) x)
        (eval P _ (sectionOfStep P s i.succ k) x)
    map_smul' c f := by
      refine Subtype.ext (Subtype.ext (funext fun x => ?_))
      exact map_smul (s.gradedProjection i).hom c (eval P _ (sectionOfStep P s i.succ f) x) }
  isIntertwining' _ := rfl

theorem project_eq_zero_iff (i : Fin n) (f : (filtration P s).subrepresentation i.succ) :
    project P s i f = 0 ↔ f.val ∈ (filtration P s).subrepresentation i.castSucc := by
  constructor
  · intro hf x
    apply (s.gradedProjection_eq_zero_iff i (eval P _ (sectionOfStep P s i.succ f) x)).mp
    exact congrArg (fun F => eval P (s.gradedRepresentation i).ρ F x) hf
  · intro hf
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    exact (s.gradedProjection_eq_zero_iff i (eval P _ (sectionOfStep P s i.succ f) x)).mpr (hf x)

variable (T : Module.End ℂ (SmoothFunctions P A.ρ)) (B : Module.End ℂ A)
    (hB : ∀ i x, x ∈ s.subrepresentation i → B x ∈ s.subrepresentation i)
    (θ : G → G) (hT : ∀ f x, eval P A.ρ (T f) x = B (eval P A.ρ f (θ x)))

include hB hT in
theorem preserves (i : Fin (n + 1)) (f : SmoothFunctions P A.ρ)
    (hf : f ∈ (filtration P s).subrepresentation i) :
    T f ∈ (filtration P s).subrepresentation i := by
  intro x
  change eval P A.ρ (T f) x ∈ s.subrepresentation i
  rw [hT]
  exact hB i _ (hf (θ x))

variable [T2Space G]
    (hcofinal : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G,
      IsCompact (L : Set G) ∧ L.toSubgroup ≤ K.toSubgroup)
    (hP : IsClosed (P : Set G)) (hA : IsSmooth A.ρ)

include hcofinal hP hA in
theorem project_surjective (i : Fin n) : Function.Surjective (project P s i) := by
  have hS := isSmooth_subrepresentation hA (s.subrepresentation i.succ)
  have hQ := isSmooth_of_surjective (s.gradedProjection i).hom (s.gradedProjection_surjective i) hS
  intro f
  obtain ⟨k, rfl⟩ := smoothInductionSurjectivity G hcofinal P hP _ _ _ _ hS hQ
    (s.gradedProjection i).hom (s.gradedProjection_surjective i) f
  let v : (s.subrepresentation i.succ).toRepresentation.IntertwiningMap A.ρ := {
    toLinearMap := (s.subrepresentation i.succ).toSubmodule.subtype
    isIntertwining' _ := rfl }
  exact ⟨⟨smoothInducedMap P v k, fun x => (eval P _ k x).property⟩, rfl⟩

/-- Grading commutes with induction, with the equivalence given by projection
of values. -/
def equiv (i : Fin n) : ((filtration P s).gradedRepresentation i).ρ.Equiv
    (smoothInduced P (s.gradedRepresentation i).ρ) :=
  (filtration P s).gradedEquivOfSurjection i (project P s i)
    (project_surjective P s hcofinal hP hA i) (project_eq_zero_iff P s i)

theorem equiv_projection (i : Fin n) (f : (filtration P s).subrepresentation i.succ) (x : G) :
    eval P _ (equiv P s hcofinal hP hA i (((filtration P s).gradedProjection i).hom f)) x =
      (s.gradedProjection i).hom (eval P _ (sectionOfStep P s i.succ f) x) := rfl

/-- The transported operator on the grade still acts by precomposition and
the operator on the values, now taken modulo the lower step. -/
theorem equiv_action (i : Fin n) (f : (filtration P s).gradedRepresentation i) (x : G) :
    eval P _ (equiv P s hcofinal hP hA i
      ((filtration P s).gradedEndomorphism T (preserves P s T B hB θ hT) i f)) x =
      s.gradedEndomorphism B hB i (eval P _ (equiv P s hcofinal hP hA i f) (θ x)) := by
  obtain ⟨k, rfl⟩ := (filtration P s).gradedProjection_surjective i f
  rw [ObjectRepFiltration.gradedEndomorphism_projection, equiv_projection,
    equiv_projection, ObjectRepFiltration.gradedEndomorphism_projection]
  exact congrArg (s.gradedProjection i).hom (Subtype.ext (hT k.val x))

end InducedGrades

section Exchange
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Subgroup G} {A : Rep.{v} ℂ P} {B : Module.End ℂ A}
    {R : Rep.{u} ℂ G} {T : Module.End ℂ R}

/-- A complementary pair of coefficient spaces exchanged by the outside
operator gives an exchanged pair upstairs. -/
theorem Exchanged.of_induced (ex : Exchanged A B)
    (q : R.ρ.Equiv (smoothInduced P A.ρ)) (θ : G → G)
    (hq : ∀ f x, eval P _ (q (T f)) x = B (eval P _ (q f) (θ x))) :
    Exchanged R T := by
  obtain ⟨e, he, hid, hswap⟩ := ex
  let E : A.ρ.IntertwiningMap A.ρ := { toLinearMap := e, isIntertwining' := he }
  let F := (q.symm.toIntertwiningMap.comp (smoothInducedMap P E)).comp q.toIntertwiningMap
  have hF (f : R) (x : G) : eval P _ (q (F f)) x = e (eval P _ (q f) x) := by
    change eval P _ (q (q.symm (smoothInducedMap P E (q f)))) x = _
    rw [Representation.Equiv.apply_symm_apply]
    rfl
  refine ⟨F.toLinearMap, F.isIntertwining', ?_, ?_⟩
  · intro f
    apply q.toLinearEquiv.injective
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    change eval P _ (q (F (F f))) x = eval P _ (q (F f)) x
    rw [hF, hF, hid]
  · intro f
    apply q.toLinearEquiv.injective
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    change eval P _ (q (F (T f))) x = eval P _ (q (T (f - F f))) x
    rw [hF, hq, hswap, hq, map_sub q]
    apply congrArg B
    change _ = eval P _ (q f) (θ x) - eval P _ (q (F f)) (θ x)
    rw [hF]

end Exchange

namespace InducedGrades
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (P : Subgroup G) {A : Rep.{v} ℂ P} {n : ℕ} (s : ObjectRepFiltration A n)
    (T : Module.End ℂ (SmoothFunctions P A.ρ)) (B : Module.End ℂ A)
    (hB : ∀ i x, x ∈ s.subrepresentation i → B x ∈ s.subrepresentation i)
    (θ : G → G) (hT : ∀ f x, eval P A.ρ (T f) x = B (eval P A.ρ f (θ x)))
    (hcofinal : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G,
      IsCompact (L : Set G) ∧ L.toSubgroup ≤ K.toSubgroup)
    (hP : IsClosed (P : Set G)) (hA : IsSmooth A.ρ)

include hcofinal hP hA hT in
/-- Reduce the orbit filtration of an induced term to a filtration of its
coefficient and models for the induced fixed grades. -/
theorem orbitFiltration {α : Type w} (F : α → Piece.{g,u} G) (c : α ↪ Fin n)
    (fixed : ∀ a, ∃ q : (smoothInduced P (s.gradedRepresentation (c a)).ρ).Equiv (F a).obj.ρ,
      ∀ f k, (∀ x, eval P _ k x = s.gradedEndomorphism B hB (c a) (eval P _ f (θ x))) →
        q k = (F a).op (q f))
    (ex : ∀ i ∉ Set.range c, Exchanged (s.gradedRepresentation i) (s.gradedEndomorphism B hB i)) :
    OrbitFiltration (Rep.of (smoothInduced P A.ρ)) T F := by
  refine ⟨n, filtration P s, preserves P s T B hB θ hT, c, ?_, ?_⟩
  · intro a
    obtain ⟨q, hq⟩ := fixed a
    refine ⟨(equiv P s hcofinal hP hA (c a)).trans q, fun f => ?_⟩
    exact hq _ _ (equiv_action P s T B hB θ hT hcofinal hP hA (c a) f)
  · intro i hi
    exact (ex i hi).of_induced (equiv P s hcofinal hP hA i) θ
      (equiv_action P s T B hB θ hT hcofinal hP hA i)

end InducedGrades
end Langlands.Endoscopy.CoTempered.ComponentEuler
