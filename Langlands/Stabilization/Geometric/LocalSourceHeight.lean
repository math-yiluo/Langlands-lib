import Langlands.Stabilization.Geometric.LocalStableRows
import Langlands.Stabilization.Geometric.LocalAlmostEpsilon
import Langlands.Stabilization.Local.Weighted.SourceExtension

/-! # Evaluation on the height slices of a source Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private StableLocalization.cut_row StableLocalization.split_support from
  Langlands.Stabilization.Local.Weighted.StableLocalizationProof
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}

/-- The rational height as a locally constant function of a stable semisimple
parameter. Finiteness inputs are needed only over inhabited fibres. -/
structure SourceHeight (M : SourceSpace F) where
  param : StableClassParameter M
  height : param.T → HeightImage M.α
  loc : IsLocallyConstant height
  factors : ∀ i : M.tests.Index, (sourceChart M).ht i =
    height ((sourceTests M.d param.P).index i)
  orbits : ∀ c, (param.fibre c).Nonempty → OrbitRepresentatives M.α (param.fibre c)
  finite : ∀ c, (param.fibre c).Nonempty → FiniteDimensional ℂ (LocalTests M.tests
    (regularNear M.tests (sourceTests M.d param.P).index {c}))

namespace SourceHeight

variable (H : SourceHeight M)

/-- The height component with its codomain expressed in source coordinates. -/
def sourceComponent (M : SourceSpace F) (y : HeightImage M.α) :
    (sourceChart M).almost.Q →ₗ[ℂ] M.tests.Q := (sourceChart M).component y

def sourceOfCompact (M : SourceSpace F) :
    M.tests.Q →ₗ[ℂ] (sourceChart M).almost.Q := (sourceChart M).ofCompact

theorem sourceComponent_eval (y : HeightImage M.α) (u : (sourceChart M).almost.Q)
    (i : M.tests.Index) :
    M.tests.eval i (sourceComponent M y u) =
      point y ((sourceChart M).ht i) * (sourceChart M).almost.eval i u :=
  Geometric.eval_component (sourceChart M) y u i

theorem sourceOfCompact_eval (x : M.tests.Q) (i : M.tests.Index) :
    (sourceChart M).almost.eval i (sourceOfCompact M x) = M.tests.eval i x :=
  Geometric.eval_ofCompact (sourceChart M) x i

abbrev parameter := sourceTests M.d H.param.P
abbrev Occupied := {c // (H.param.fibre c).Nonempty}

def centre (c : H.Occupied) : GermCentre M :=
  ⟨H.param, c.val, c.property, H.orbits _ c.property, H.finite _ c.property⟩

theorem occupied (x : rationalPoints M.G) :
    (H.param.fibre (H.param.P.value x)).Nonempty := by
  obtain ⟨s, -, hs, v, hv, hu, rfl⟩ := H.param.jordan.decomposes x
  exact ⟨s, hs, (H.param.jordan.constant s hs v hv hu).symm⟩

theorem supported (c : H.Occupied) :
    H.parameter.supported {c.val} = (H.centre c).distributions := by
  rw [H.parameter.supported_eq_sum (finite_singleton _), iSup_singleton,
    GermCentre.distributions_eq, regularNear_singleton]
  rfl

theorem supported_empty {c : H.param.T} (hc : ¬(H.param.fibre c).Nonempty)
    {δ : Dist M.tests} (hd : δ ∈ H.parameter.supported {c}) : δ = 0 := by
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := M.tests.kernel.mkQ_surjective f
  apply hd g
  intro x hx
  exact (hc ((show H.param.P.value x = c from hx) ▸ H.occupied x)).elim

/-- Evaluation on a distribution by summing over the heights. -/
def value (δ : Dist M.tests) (u : (sourceChart M).almost.Q) : ℂ :=
  ∑ᶠ y, δ (sourceComponent M y u)

theorem slice (c : H.param.T) (u : (sourceChart M).almost.Q)
    {δ : Dist M.tests} (hd : δ ∈ geometricAt M.tests (classFilter H.parameter.index c))
    (y : HeightImage M.α) :
    δ (sourceComponent M y u) =
      point y (H.height c) * δ (sourceComponent M (H.height c) u) := by
  rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
  apply (Submodule.mem_dualAnnihilator δ).mp hd
  change ∀ᶠ i in classFilter H.parameter.index c, M.tests.eval i _ = 0
  filter_upwards [(H.loc.eventually_eq c).comap H.parameter.index] with i hi
  change H.height (H.parameter.index i) = H.height c at hi
  rw [map_sub, map_smul]
  rw [sourceComponent_eval, sourceComponent_eval, H.factors, hi]
  simp [point]

/-- A common description of ordinary and stable rows. The cut identity also
controls the dual of the quotient by their joint kernel. -/
structure Evaluations (H : SourceHeight M) where
  row : M.tests.Index → Dist M.tests
  cut : ∀ {V : Set H.param.T} (hv : IsClopen V) (x : M.tests.Q) (i : M.tests.Index)
    [Decidable (H.parameter.index i ∈ V)],
    row i (H.parameter.project hv x) = if H.parameter.index i ∈ V then row i x else 0

def ordinary : H.Evaluations where
  row := M.tests.eval
  cut hv x i _ := H.parameter.eval_project hv x i

def stable (R : StableSource M) : H.Evaluations where
  row i := (sourceStableRow R i).val
  cut hv x i _ := by
    refine (StableLocalization.cut_row R H.param hv i x).trans ?_
    split
    · next hi => exact (ite_eq_left (show H.parameter.index i ∈ _ from hi)).symm
    · next hi => exact (ite_eq_right (show H.parameter.index i ∉ _ from hi)).symm

namespace Evaluations

variable {H} (E : H.Evaluations)

def dual : Submodule ℂ (Dist M.tests) := (⨅ i, LinearMap.ker (E.row i)).dualAnnihilator

theorem ordinary_dual (H : SourceHeight M) : H.ordinary.dual = ⊤ := by
  apply top_unique
  intro δ _
  refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
  have h : f = 0 := (orbitalQuotient M.tests).2 f 0 fun i =>
    ((show M.tests.eval i f = 0 from (Submodule.mem_iInf _).mp hf i).trans
      (map_zero (M.tests.eval i)).symm)
  rw [h, map_zero]

theorem stable_dual (H : SourceHeight M) (R : StableSource M) :
    (H.stable R).dual = stableDual M.tests (sourceRows M R) := rfl

theorem cut_mem {V : Set H.param.T} (hv : IsClopen V) (δ : Dist M.tests) (hd : δ ∈ E.dual) :
    (H.parameter.project hv).dualMap δ ∈ E.dual := by
  classical
  refine (Submodule.mem_dualAnnihilator _).mpr fun f hf =>
    (Submodule.mem_dualAnnihilator _).mp hd (H.parameter.project hv f) ?_
  rw [Submodule.mem_iInf]
  intro i
  rw [LinearMap.mem_ker, E.cut]
  split
  · exact (Submodule.mem_iInf _).mp hf i
  · rfl

theorem row_mem (i : M.tests.Index) :
    E.row i ∈ geometricAt M.tests (classFilter H.parameter.index (H.parameter.index i)) := by
  classical
  refine (Submodule.mem_dualAnnihilator _).mpr fun f hf => ?_
  obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp hf)
  obtain ⟨V, hv, hcv, hvw⟩ := exists_isClopen_mem_of_isOpen ho hc
  have hz : H.parameter.project hv f = 0 := by
    apply (orbitalQuotient M.tests).2
    intro j
    rw [map_zero, H.parameter.eval_project]
    split
    · next hj => exact hw (hvw hj) j rfl
    · rfl
  simpa only [hz, map_zero, ite_eq_left hcv] using (E.cut hv f i).symm

def eval (i : M.tests.Index) : (sourceChart M).almost.Q →ₗ[ℂ] ℂ :=
  (E.row i).comp (sourceComponent M (H.height (H.parameter.index i)))

theorem eval_ofCompact (i : M.tests.Index) (x : M.tests.Q) :
    E.eval i (sourceOfCompact M x) = E.row i x := by
  rw [eval, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  apply (Submodule.mem_dualAnnihilator _).mp (E.row_mem i)
  change ∀ᶠ j in classFilter H.parameter.index (H.parameter.index i), M.tests.eval j _ = 0
  filter_upwards [(H.loc.eventually_eq (H.parameter.index i)).comap H.parameter.index] with j hj
  change H.height (H.parameter.index j) = H.height (H.parameter.index i) at hj
  rw [map_sub]
  rw [sourceComponent_eval, sourceOfCompact_eval, H.factors, hj]
  simp [point]

theorem eval_component (i : M.tests.Index) (u : (sourceChart M).almost.Q)
    (y : HeightImage M.α) :
    E.row i (sourceComponent M y u) =
      point y (H.height (H.parameter.index i)) * E.eval i u :=
  H.slice _ u (E.row_mem i) y

theorem eventually_component (u : (sourceChart M).almost.Q) (c : H.param.T) :
    ∀ᶠ i in classFilter H.parameter.index c,
      E.row i (sourceComponent M (H.height c) u) = E.eval i u := by
  filter_upwards [(H.loc.eventually_eq c).comap H.parameter.index] with i hi
  change H.height (H.parameter.index i) = H.height c at hi
  rw [← hi]
  rfl

/-- The local identities on the individual fibres determine every geometric
evaluation in the dual, including finite sums over distinct heights. -/
theorem value_eq (u : (sourceChart M).almost.Q) (l : Module.Dual ℂ (Dist M.tests))
    (he : ∀ c : H.Occupied, ∀ δ ∈ E.dual, δ ∈ (H.centre c).distributions →
      δ (sourceComponent M (H.height c.val) u) = l δ)
    {δ : Dist M.tests} (hg : δ ∈ sourceGeom M) (hd : δ ∈ E.dual) :
    Function.HasFiniteSupport (fun y => δ (sourceComponent M y u)) ∧
      value δ u = l δ := by
  obtain ⟨S, hs, hS⟩ := sourceGeom_support M H.param.P hg
  have hm := StableLocalization.split_support H.parameter E.dual
    (fun _ hv => E.cut_mem hv) hs (show δ ∈ E.dual ⊓ H.parameter.supported S from ⟨hd, hS⟩)
  refine Submodule.iSup_induction (fun c => E.dual ⊓ H.parameter.supported {c})
    (motive := fun d => Function.HasFiniteSupport (fun y => d (sourceComponent M y u)) ∧
      value d u = l d) hm ?_ ?_ ?_
  · rintro c d ⟨hd, hc⟩
    by_cases ho : (H.param.fibre c).Nonempty
    · have hs : d ∈ (H.centre ⟨c, ho⟩).distributions := (H.supported ⟨c, ho⟩).le hc
      have hh : d ∈ geometricAt M.tests (classFilter H.parameter.index c) := by
        rw [H.parameter.supported_eq_sum (finite_singleton c), iSup_singleton] at hc
        exact hc
      have hz (y) (hy : y ≠ H.height c) : d (sourceComponent M y u) = 0 := by
        rw [H.slice _ u hh]
        simp [point, Ne.symm hy]
      refine ⟨(finite_singleton (H.height c)).subset ?_, ?_⟩
      · exact fun y h => of_not_not fun hy => h (hz y hy)
      · exact (finsum_eq_single (fun y => d (sourceComponent M y u))
          (H.height c) hz).trans (he ⟨c, ho⟩ d hd hs)
    · rw [H.supported_empty ho hc]
      simp [value, Function.HasFiniteSupport]
  · simp [value, Function.HasFiniteSupport]
  · rintro d e ⟨hd, hd'⟩ ⟨he, he'⟩
    refine ⟨hd.add he, ?_⟩
    rw [map_add, ← hd', ← he']
    exact finsum_add_distrib hd he

end Evaluations
end SourceHeight
end Langlands.Stabilization.Geometric
