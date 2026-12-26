import Langlands.Stabilization.Geometric.LocalSourceGerms
import Langlands.Stabilization.Local.Weighted.EquisingularComparisonProof
import Langlands.Stabilization.Local.Weighted.StableLocalizationProof

/-! # Stable local tests and detection on the common regular locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
open private row_eq from Langlands.Stabilization.Local.Weighted.SourceStabilityProof
open private StableLocalization.cut_row from
  Langlands.Stabilization.Local.Weighted.StableLocalizationProof

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L : SourceLevi X M} {D : GermCentre M} (R : StableSource M)

/-- The stable quotient of compact invariant tests on the source. -/
abbrev sourceStableTests := M.tests.Q ⧸ stableKernel M.tests (sourceRows M R)

/-- Evaluation on the quotient by any stable distribution. -/
def sourceStableValue (δ : stableDual M.tests (sourceRows M R)) :
    Module.Dual ℂ (sourceStableTests R) :=
  (stableKernel M.tests (sourceRows M R)).dualQuotEquivDualAnnihilator.symm δ

/-- The stable regular sum indexed by a regular point of the source. -/
def sourceStableRow (i : M.tests.Index) : stableDual M.tests (sourceRows M R) :=
  ⟨stableRow M.tests (sourceRows M R) i, ((sourceStabilityLaws M M).2.1 R i).1.2⟩

@[simp]
theorem sourceStableValue_mk (δ : stableDual M.tests (sourceRows M R)) (f : M.tests.Q) :
    sourceStableValue R δ (Submodule.Quotient.mk f) = δ.val f := rfl

variable [CharZero F]

/-- A subspace containing nearby ordinary rows on the common regular locus also
contains the corresponding stable rows. -/
theorem eventually_sourceStableRow_mem {H : Submodule ℂ (Dist M.tests)}
    (h : ∀ᶠ i in sourceRegularNear L D, M.tests.eval i ∈ H) :
    ∀ᶠ i in sourceRegularNear L D, (sourceStableRow R i).val ∈ H := by
  erw [sourceRegularNear, eventually_inf_principal, regularNear, eventually_comap] at h ⊢
  filter_upwards [h] with y hy
  intro i hi hreg
  change stableRow M.tests (sourceRows M R) i ∈ H
  erw [row_eq M R i]
  apply Submodule.sum_mem
  intro r hr
  have he : D.index r = D.index i :=
    ((D.param.classes i.val r.val (M.D.model i).semisimple (M.D.model r).semisimple).mpr
      ((R.classes i).stable r hr)).symm
  exact hy r (he.trans hi)
    (((L.L.corresponds_regular ⟨i, hreg⟩).image r.val ⟨r.property, (R.classes i).stable r hr⟩).1)

/-- The ordinary equisingular restriction for evaluations suffices also for
stable sums on the same common regular locus. -/
theorem tendsto_sourceStableRow
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L))) :
    Tendsto (fun i => (sourceStableRow R i).val) (sourceRegularNear L D)
      (D.near (stableEquisingularSupport L R)) := by
  have hn : Tendsto M.tests.eval (sourceRegularNear L D)
      (nearClasses M.tests D.index {D.c}) := ht.mono_right inf_le_left
  apply tendsto_inf.mpr
  constructor
  · intro A hA
    obtain ⟨U, hu, ha⟩ := (mem_nearClasses M.tests D.index {D.c} A).mp hA
    have he : ∀ᶠ i in sourceRegularNear L D, M.tests.eval i ∈ supportedOn M.tests D.index U :=
      hn ((mem_nearClasses M.tests D.index {D.c} _).mpr ⟨U, hu, Subset.rfl⟩)
    exact (eventually_sourceStableRow_mem R he).mono fun _ hi => ha hi
  · apply tendsto_principal.mpr
    exact (eventually_sourceStableRow_mem R (ht.eventually (D.eventually_mem _))).mono
      fun i hi => ⟨hi, (sourceStableRow R i).property⟩

/-- The ordinary projection of the stable row is eventually stable over the centre
and represents the row on any given stable test. -/
theorem sourceStableRow_germ
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    (f : sourceStableTests R) :
    ∀ᶠ i in sourceRegularNear L D,
      ∃ δ : stableDual M.tests (sourceRows M R), δ.val = D.ordinary (sourceStableRow R i).val ∧
        δ.val ∈ D.distributions ∧ sourceStableValue R δ f = sourceStableValue R (sourceStableRow R i) f := by
  let : FiniteDimensional ℂ (LocalTests M.tests (regularNear M.tests D.index {D.c})) := D.finite
  have hn : Tendsto (fun i => (sourceStableRow R i).val) (sourceRegularNear L D)
      (nearClasses M.tests D.index {D.c}) := (tendsto_sourceStableRow R ht).mono_right inf_le_left
  obtain ⟨u, rfl⟩ := (stableKernel M.tests (sourceRows M R)).mkQ_surjective f
  have hg := shalikaProjection_represents M.tests D.index {D.c}
  filter_upwards [hn.eventually (eventually_stable_germ M.tests (sourceRows M R) D.index {D.c} hg),
    hn.eventually (hg.2 u)] with i hs he
  exact ⟨⟨_, hs (sourceStableRow R i).property⟩, rfl, D.ordinary_mem _, he⟩

/-- A test vanishing on nearby common regular stable sums annihilates every
stable distribution over the centre. -/
theorem sourceStableValue_zero_of_germ {f : sourceStableTests R}
    (h : ∀ᶠ i in sourceRegularNear L D, sourceStableValue R (sourceStableRow R i) f = 0)
    (δ : stableDual M.tests (sourceRows M R)) (hδ : δ.val ∈ D.distributions) :
    sourceStableValue R δ f = 0 := by
  classical
  obtain ⟨u, rfl⟩ := (stableKernel M.tests (sourceRows M R)).mkQ_surjective f
  erw [sourceRegularNear, eventually_inf_principal, regularNear_singleton] at h
  obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
  obtain ⟨V, hv, hcv, hvw⟩ := exists_isClopen_mem_of_isOpen ho hc
  let A := sourceTests M.d D.param.P
  have hz : A.project hv u ∈ stableKernel M.tests (sourceRows M R) := by
    apply Equisingular.stable_detect L R
    intro i hi
    refine (StableLocalization.cut_row R D.param hv i u).trans ?_
    split
    · next hm => exact hw (hvw hm) i rfl hi
    · rfl
  rw [D.distributions_eq, geometricAt, Submodule.mem_dualAnnihilator] at hδ
  have hn : u - A.project hv u ∈ vanishing M.tests (regularNear M.tests D.index {D.c}) := by
    change ∀ᶠ i in regularNear M.tests D.index {D.c}, M.tests.eval i (u - A.project hv u) = 0
    rw [regularNear_singleton]
    apply eventually_comap.mpr
    filter_upwards [hv.isOpen.mem_nhds hcv] with y hy i hi
    have hi' : A.index i ∈ V := show D.index i ∈ V by rw [hi]; exact hy
    rw [map_sub, A.eval_project hv u, ite_eq_left hi', sub_self]
  have he := hδ _ hn
  rw [map_sub, (Submodule.mem_dualAnnihilator δ.val).mp δ.property _ hz, sub_zero] at he
  exact he

theorem sourceStableValue_ext
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    (f g : sourceStableTests R) :
    (∀ᶠ i in sourceRegularNear L D, sourceStableValue R (sourceStableRow R i) f =
      sourceStableValue R (sourceStableRow R i) g) ↔
    (∀ δ : stableDual M.tests (sourceRows M R), δ.val ∈ D.distributions →
      sourceStableValue R δ f = sourceStableValue R δ g) := by
  constructor
  · intro h δ hδ
    have hz : ∀ᶠ i in sourceRegularNear L D, sourceStableValue R (sourceStableRow R i) (f - g) = 0 :=
      h.mono fun i hi => by rw [map_sub, hi, sub_self]
    simpa only [map_sub, sub_eq_zero] using sourceStableValue_zero_of_germ R hz δ hδ
  · intro h
    filter_upwards [sourceStableRow_germ R ht (f - g)] with i hi
    obtain ⟨δ, _, hδ, he⟩ := hi
    rw [map_sub, map_sub, h δ hδ, sub_self, eq_comm, sub_eq_zero] at he
    exact he

/-- Interpolate a linear family of values on the singular space and project the
result to stable tests. The nearby values are computed with the ordinary projection
applied to the stable sums. -/
theorem exists_source_stable_interpolant
    (ht : Tendsto M.tests.eval (sourceRegularNear L D) (D.near (equisingularSupport L)))
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests) :
    ∃ e : X.tests.Q →ₗ[ℂ] sourceStableTests R,
      (∀ f, ∀ δ : stableDual M.tests (sourceRows M R), δ.val ∈ D.distributions →
        sourceStableValue R δ (e f) = I δ.val f) ∧
      ∀ f, ∀ᶠ i in sourceRegularNear L D,
        sourceStableValue R (sourceStableRow R i) (e f) =
          I (D.ordinary (sourceStableRow R i).val) f := by
  let A := geometricAt M.tests (sourceRegularNear L D)
  have hA : D.distributions = A := by
    rw [D.distributions_eq]
    unfold A geometricAt
    rw [sourceRegularNear_vanishing]
  let : FiniteDimensional ℂ (LocalTests M.tests (sourceRegularNear L D)) := by
    unfold LocalTests
    rw [sourceRegularNear_vanishing]
    exact D.finite
  let E : M.tests.Q →ₗ[ℂ] Module.Dual ℂ A := A.subtype.dualMap.comp (Module.Dual.eval ℂ M.tests.Q)
  have hs : Function.Surjective E := by
    intro δ
    obtain ⟨u, hu, -⟩ := exists_localRepresentative (isGerm_sourceRegularNear L D) δ
    exact ⟨u, LinearMap.ext hu⟩
  obtain ⟨s, h⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let Δ := (I.comp A.subtype).dualMap.comp (Module.Dual.eval ℂ X.tests.Q)
  let e := (stableKernel M.tests (sourceRows M R)).mkQ.comp (s.comp Δ)
  have hval (f) (δ : stableDual M.tests (sourceRows M R)) (hδ : δ.val ∈ D.distributions) :
      sourceStableValue R δ (e f) = I δ.val f :=
    LinearMap.congr_fun (LinearMap.congr_fun h (Δ f)) ⟨δ.val, hA.le hδ⟩
  refine ⟨e, hval, fun f => ?_⟩
  filter_upwards [sourceStableRow_germ R ht (e f)] with i hi
  obtain ⟨δ, hδ, hm, he⟩ := hi
  rw [← he, hval f δ hm, hδ]

end Langlands.Stabilization.Geometric
