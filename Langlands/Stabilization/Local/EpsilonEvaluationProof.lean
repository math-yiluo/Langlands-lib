import Langlands.Stabilization.Local.EpsilonEvaluation
import Langlands.Stabilization.Local.OrbitalExtensionProof

/-! # The height formula and the ordinary germ identity -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.Weighted.OrbitalGerm Weighted
open Endoscopy.Weighted (classFilter)

universe u v w z

variable {M : LeviChart.{u,v,w}} {Y : Type z} [TopologicalSpace Y] {p : M.Index → Y}

namespace Parameters

variable (P : Parameters M p)

theorem height_near (y : Y) : ∀ᶠ i in classFilter p y, M.orb.ht i = P.height y := by
  apply eventually_comap.mpr
  exact (P.loc.eventually_eq y).mono fun z hz i hi => by rw [P.factor, hi, hz]

theorem wrong_height {y : Y} {δ : Dist M.orb.compact}
    (hδ : δ ∈ geometricAt M.orb.compact (classFilter p y)) (a : M.A) (ha : a ≠ P.height y) :
    δ.comp (M.orb.component a) = 0 := by
  apply LinearMap.ext
  intro x
  apply (Submodule.mem_dualAnnihilator δ).mp hδ
  exact (P.height_near y).mono fun i hi => by
    simp [M.orb.eval_component, HeightChart.point, hi, Ne.symm ha]

include P in
theorem finite_components (δ : Dist M.orb.compact)
    (hδ : δ ∈ supportedOn M.orb.compact p Set.univ) :
    Function.HasFiniteSupport (fun a => δ.comp (M.orb.component a)) := by
  refine Submodule.iSup_induction (fun y : (Set.univ : Set Y) =>
    geometricAt M.orb.compact (classFilter p y.val)) (motive := fun d =>
      Function.HasFiniteSupport (fun a => d.comp (M.orb.component a))) hδ ?_ ?_ ?_
  · intro y d hd
    apply (Set.finite_singleton (P.height y.val)).subset
    intro a ha
    by_contra h
    exact ha (P.wrong_height hd a h)
  · simp [Function.HasFiniteSupport]
  · intro d e hd he
    exact hd.add he

/-- Sum of the component forms on the geometric subspace. -/
def onGeometric : supportedOn M.orb.compact p Set.univ →ₗ[ℂ] Module.Dual ℂ M.orb.almost.Q where
  toFun d := ∑ᶠ a, d.val.comp (M.orb.component a)
  map_add' d e := finsum_add_distrib (P.finite_components d.val d.property)
    (P.finite_components e.val e.property)
  map_smul' c d := (smul_finsum' c (P.finite_components d.val d.property)).symm

theorem exists_evaluation : ∃ R, P.IsEvaluation R := by
  obtain ⟨R, hR⟩ := P.onGeometric.exists_extend
  refine ⟨R, fun y δ hδ => ?_⟩
  have hd : δ ∈ supportedOn M.orb.compact p Set.univ :=
    (le_iSup (fun c : (Set.univ : Set Y) => geometricAt M.orb.compact (classFilter p c.val))
      ⟨y, Set.mem_univ y⟩) hδ
  calc
    R δ = P.onGeometric ⟨δ, hd⟩ := DFunLike.congr_fun hR ⟨δ, hd⟩
    _ = δ.comp (M.orb.component (P.height y)) :=
      finsum_eq_single (fun a => δ.comp (M.orb.component a)) (P.height y) (P.wrong_height hδ)

variable {P} {R : Dist M.orb.compact →ₗ[ℂ] Module.Dual ℂ M.orb.almost.Q}

theorem IsEvaluation.regular (hR : P.IsEvaluation R) (i : M.Index) :
    R (M.orb.compact.eval i) = M.orb.almost.eval i := by
  have h : M.orb.compact.eval i ∈ geometricAt M.orb.compact (classFilter p (p i)) := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    exact mem_of_mem_nhds (eventually_comap.mp hf) i rfl
  rw [hR (p i) _ h]
  apply LinearMap.ext
  intro x
  simp [M.orb.eval_component, HeightChart.point, P.factor]

theorem IsEvaluation.on_class (hR : P.IsEvaluation R) {y : Y} {δ : Dist M.orb.compact}
    (hδ : δ ∈ geometricAt M.orb.compact (classFilter p y)) (f : M.orb.compact.Q) :
    R δ (M.orb.ofCompact f) = δ f := by
  rw [hR y δ hδ, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  apply (Submodule.mem_dualAnnihilator δ).mp hδ
  exact (P.height_near y).mono fun i hi => by
    simp [M.orb.eval_component, M.orb.eval_ofCompact, HeightChart.point, hi]

theorem IsEvaluation.on_region (hR : P.IsEvaluation R) {U : Set Y} {a : M.A}
    (hU : ∀ y ∈ U, P.height y = a) (δ : Dist M.orb.compact)
    (hδ : δ ∈ supportedOn M.orb.compact p U) : R δ = δ.comp (M.orb.component a) := by
  refine Submodule.iSup_induction (fun y : U => geometricAt M.orb.compact (classFilter p y.val))
    (motive := fun d => R d = d.comp (M.orb.component a)) hδ ?_ ?_ ?_
  · intro y d hd
    rw [hR y.val d hd, hU y.val y.property]
  · rw [map_zero, LinearMap.zero_comp]
  · intro d e hd he
    rw [map_add, hd, he, LinearMap.add_comp]

end Parameters

theorem evaluation : EvaluationStatement.{u,v,w,z} := by
  intro M Y _ p P
  refine ⟨P.exists_evaluation, fun R hR => ⟨hR.regular, fun δ hδ => ?_⟩⟩
  refine Submodule.iSup_induction (fun y : (Set.univ : Set Y) =>
    geometricAt M.orb.compact (classFilter p y.val)) (motive := fun d =>
      Function.HasFiniteSupport (fun a => d.comp (M.orb.component a)) ∧
      R d = ∑ᶠ a, d.comp (M.orb.component a) ∧
      ∀ f, R d (M.orb.ofCompact f) = d f) hδ ?_ ?_ ?_
  · intro y d hd
    refine ⟨P.finite_components d (eval_le (M := M) (p := p) y hd), ?_, hR.on_class hd⟩
    rw [hR y.val d hd]
    exact (finsum_eq_single (fun a => d.comp (M.orb.component a)) (P.height y.val)
      (P.wrong_height hd)).symm
  · simp [Function.HasFiniteSupport]
  · rintro d e ⟨hd, hd', hd''⟩ ⟨he, he', he''⟩
    refine ⟨hd.add he, ?_, fun f => ?_⟩
    · rw [map_add, hd', he']
      exact (finsum_add_distrib hd he).symm
    · simp [hd'', he'']
where
  eval_le {M : LeviChart.{u,v,w}} {Y : Type z} [TopologicalSpace Y] {p : M.Index → Y}
      (y : (Set.univ : Set Y)) :
      geometricAt M.orb.compact (classFilter p y.val) ≤ supportedOn M.orb.compact p Set.univ :=
    le_iSup (fun c : (Set.univ : Set Y) => geometricAt M.orb.compact (classFilter p c.val)) y

theorem evaluationGerm (hs : OrdinaryShalikaLaws.{u,w,z}) : EvaluationGermStatement.{u,v,w,z} := by
  intro M Y _ p P R hR x y
  obtain ⟨_, hnear, hg, _⟩ := hs M.orb.compact Y p {y} (Set.finite_singleton _)
  let U := {z | P.height z = P.height y}
  have hu : U ∈ 𝓝ˢ {y} := by rw [nhdsSet_singleton]; exact P.loc.eventually_eq y
  have hU : ∀ᶠ d in nearClasses M.orb.compact p {y}, d ∈ supportedOn M.orb.compact p U :=
    (hnear _).mpr ⟨U, hu, Set.Subset.rfl⟩
  filter_upwards [hU, hg.2 (M.orb.component (P.height y) x)] with d hd he
  have hgd : shalikaProjection M.orb.compact p {y} d ∈
      geometricAt M.orb.compact (classFilter p y) := by
    have h := hg.1 (LinearMap.mem_range_self _ d)
    rw [regularNear, nhdsSet_singleton] at h
    exact h
  rw [hR y _ hgd, hR.on_region (a := P.height y) (fun _ h => h) d hd]
  exact he

theorem epsilonEvaluation : EpsilonEvaluationStatement.{u,v,w,z} :=
  ⟨evaluation, evaluationGerm⟩

end Langlands.Stabilization.Local.Epsilon
