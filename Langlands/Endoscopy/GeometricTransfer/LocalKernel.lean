import Langlands.Endoscopy.GeometricTransfer.Equations
import Langlands.Endoscopy.GeometricTransfer.Transpose

/-! # Localization of the elliptic image and the supported kernel -/

noncomputable section
namespace Langlands.Endoscopy.GeometricTransfer.ClopenTests

open Set SimultaneousTransfer
universe u v w z
variable {T : Type z} [TopologicalSpace T] {A : Tests.{u,v}} {X : Type w}
    (P : ClopenTests A X T) {U : Set T}

theorem project_idem (hu : IsClopen U) (x : A.Q) :
    P.project hu (P.project hu x) = P.project hu x := by
  classical
  apply (orbitalQuotient A).2
  intro i
  rw [P.eval_project, P.eval_project]
  split <;> rfl

end Langlands.Endoscopy.GeometricTransfer.ClopenTests

namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram

open Set GeometricTransfer Module
universe u v w z t
variable (D : Diagram.{u,v,w}) (T : Type z) [TopologicalSpace T]

/-- A common parameter for paired and auxiliary spaces, with the clopen actions
intertwined by symmetries and restrictions. -/
structure Cuts where
  points : D.Plus → Type t
  auxPoints : ∀ e, D.Irrelevant e → Type t
  stable : ∀ i, ClopenTests (D.stable i) (points i) T
  auxiliary : ∀ e r, ClopenTests (D.auxiliary e r) (auxPoints e r) T
  symmetry : ∀ i g, g ∈ D.aut i → (stable i).Respects (stable i) g.toLinearMap
  relevant : ∀ e r, (stable (D.top e)).Respects (stable (D.pair e r)) (D.restrict e r)
  irrelevant : ∀ e r, (stable (D.top e)).Respects (auxiliary e r) (D.auxRestrict e r)

namespace Cuts
variable {D T} (C : D.Cuts.{u,v,w,z,t} T) {U S : Set T}

def ellProject (hu : IsClopen U) (y : D.Elliptic) : D.Elliptic :=
  fun e => (C.stable (D.top e)).project hu (y e)

theorem atPair_project (hu : IsClopen U) (y : D.Elliptic) {i : D.Plus} (a : D.Occurrence i) :
    D.atPair a (C.ellProject hu y) = (C.stable i).project hu (D.atPair a y) := by
  cases a with
  | top e => rfl
  | levi e r => exact C.relevant e r hu (y e)

def equationPoints : D.Equation → Type t
  | .irrelevant e r => C.auxPoints e r
  | .fixedPart i _ => C.points i
  | .common i _ _ => C.points i

def equationCuts (k : D.Equation) :
    ClopenTests (D.equationTests k) (C.equationPoints k) T :=
  match k with
  | .irrelevant e r => C.auxiliary e r
  | .fixedPart i _ => C.stable i
  | .common i _ _ => C.stable i

def ellAway (S : Set T) : Submodule ℂ D.Elliptic :=
  ⨅ e, ((C.stable (D.top e)).away S).comap (LinearMap.proj e)

theorem mem_ellAway (y : D.Elliptic) :
    y ∈ C.ellAway S ↔ ∀ e, y e ∈ (C.stable (D.top e)).away S :=
  Submodule.mem_iInf _

variable [∀ i, Finite (D.aut i)]

theorem equation_project (hu : IsClopen U) (y : D.Elliptic) (k : D.Equation) :
    D.equationMap k (C.ellProject hu y) = (C.equationCuts k).project hu (D.equationMap k y) := by
  have havg (i : D.Plus) := average_commute (D.aut i) ((C.stable i).project hu)
    (fun g hg x => C.symmetry i g hg hu x)
  cases k with
  | irrelevant e r => exact C.irrelevant e r hu (y e)
  | fixedPart i a =>
    change residual (D.aut i) (D.atPair a (C.ellProject hu y)) =
      (C.stable i).project hu (residual (D.aut i) (D.atPair a y))
    rw [C.atPair_project, residual_apply, residual_apply, havg, map_sub]
  | common i a b =>
    change average (D.aut i) (D.atPair a (C.ellProject hu y) - D.atPair b (C.ellProject hu y)) =
      (C.stable i).project hu (average (D.aut i) (D.atPair a y - D.atPair b y))
    rw [C.atPair_project, C.atPair_project, ← map_sub, havg]

variable [ZeroDimensionalSpace T]

omit [∀ i, Finite (D.aut i)] in
theorem ellAway_iff (hS : S.Finite) (y : D.Elliptic) :
    y ∈ C.ellAway S ↔ ∃ V : Set T, ∃ hv : IsClopen V, S ⊆ V ∧ C.ellProject hv y = 0 := by
  rw [C.mem_ellAway]
  constructor
  · intro h
    choose V hv hs hz using fun e => ((C.stable (D.top e)).mem_away_iff hS (y e)).mp (h e)
    have hu := isClopen_iInter_of_finite hv
    exact ⟨_, hu, subset_iInter hs, funext fun e =>
      (C.stable (D.top e)).project_zero_of_subset hu (iInter_subset V e) (hz e)⟩
  · rintro ⟨V, hv, hs, hz⟩ e
    exact ((C.stable (D.top e)).mem_away_iff hS (y e)).mpr ⟨V, hv, hs, congrFun hz e⟩

omit [∀ i, Finite (D.aut i)] in
theorem sub_project_mem (hS : S.Finite) (hu : IsClopen U) (hs : S ⊆ U) (y : D.Elliptic) :
    y - C.ellProject hu y ∈ C.ellAway S := by
  refine (C.mem_ellAway _).mpr fun e => ?_
  apply ((C.stable (D.top e)).mem_away_iff hS _).mpr
  refine ⟨U, hu, hs, ?_⟩
  rw [Pi.sub_apply, map_sub]
  exact sub_eq_zero.mpr ((C.stable (D.top e)).project_idem hu (y e)).symm

theorem away_le_equation (hS : S.Finite) (k : D.Equation) :
    C.ellAway S ≤ ((C.equationCuts k).away S).comap (D.equationMap k) := by
  intro y hy
  obtain ⟨V, hv, hs, hz⟩ := (C.ellAway_iff hS y).mp hy
  exact ((C.equationCuts k).mem_away_iff hS _).mpr
    ⟨V, hv, hs, by rw [← C.equation_project, hz, map_zero]⟩

variable [Finite D.Equation]

/-- Any tuple satisfying the localized equations agrees near the fibers with a
globally simultaneous tuple. -/
theorem localized_image (cov : D.Covered) (hS : S.Finite) :
    D.projected ⊔ C.ellAway S =
      ⨅ k, ((C.equationCuts k).away S).comap (D.equationMap k) := by
  refine le_antisymm (le_iInf fun k => sup_le ?_ (C.away_le_equation hS k)) ?_
  · intro y hy
    change D.equationMap k y ∈ (C.equationCuts k).away S
    rw [(D.projected_iff_equations cov y).mp hy k]
    exact Submodule.zero_mem _
  intro y hy
  have h (k : D.Equation) : D.equationMap k y ∈ (C.equationCuts k).away S :=
    (Submodule.mem_iInf _).mp hy k
  choose V hv hs hz using fun k => ((C.equationCuts k).mem_away_iff hS _).mp (h k)
  have hu := isClopen_iInter_of_finite hv
  refine Submodule.mem_sup.mpr ⟨C.ellProject hu y, ?_, _, C.sub_project_mem hS hu
    (subset_iInter hs) y, add_sub_cancel _ _⟩
  apply (D.projected_iff_equations cov _).mpr
  intro k
  rw [C.equation_project]
  exact (C.equationCuts k).project_zero_of_subset hu (iInter_subset V k) (hz k)

variable [T2Space T]

omit [∀ i, Finite (D.aut i)] [Finite D.Equation] in
theorem dualStable_supported (hS : S.Finite) (i : D.Plus) :
    DualStable (D.aut i) ((C.stable i).supported S) := by
  rw [(C.stable i).supported_eq_annihilator hS]
  exact dualStable_annihilator _ _ fun g hg _ hx =>
    (C.stable i).away_le_comap _ hS (C.symmetry i g hg) hx

omit [∀ i, Finite (D.aut i)] [Finite D.Equation] in
theorem equation_supported (hS : S.Finite) (k : D.Equation) :
    ((C.equationCuts k).away S).dualAnnihilator =
      D.equationForms (fun i => (C.stable i).supported S)
        (fun e r => (C.auxiliary e r).supported S) k := by
  rw [← (C.equationCuts k).supported_eq_annihilator hS]
  cases k <;> rfl

/-- The supported kernel in the dual of the elliptic tuple space. -/
theorem kernel_eq_relations (cov : D.Covered) (hS : S.Finite)
    {L : D.source.Q →ₗ[ℂ] D.Elliptic} (image : LinearMap.range L = D.projected) :
    LinearMap.ker L.dualMap ⊓ (C.ellAway S).dualAnnihilator =
      D.relations (fun i => (C.stable i).supported S) (fun e r => (C.auxiliary e r).supported S) := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, image, ← Submodule.dualAnnihilator_sup_eq,
    C.localized_image cov hS, Subspace.dualAnnihilator_iInf_eq, D.relations_eq_iSup]
  exact iSup_congr fun k => by rw [annihilator_comap, C.equation_supported hS]

end Cuts
end Langlands.Endoscopy.SimultaneousTransfer.Diagram
