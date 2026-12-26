import Langlands.Stabilization.Geometric.LocalShalikaGerm
import Langlands.Stabilization.Local.Weighted.TransferFibres
import Langlands.Stabilization.Local.Weighted.GermsProof
import Langlands.Endoscopy.SimultaneousTransfer.StableSeparation

/-! # Local interpolation on endoscopic auxiliary Levis -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y V : StableSpace F}

/-- A stable semisimple parameter downstairs and local finiteness of the stable
test quotient upstairs, for the given auxiliary central character. -/
structure AuxiliaryCentre (Y : StableSpace F) where
  fibres : StableFibres Y
  c : fibres.T
  finite : FiniteDimensional ℂ (LocalTests Y.tests
    (regularNear Y.tests (stableTests Y.s fibres.Q).index {c}))

namespace AuxiliaryCentre

variable (D : AuxiliaryCentre Y)

abbrev index := (stableTests Y.s D.fibres.Q).index
abbrev distributions := D.fibres.over D.c
abbrev projection := shalikaProjection Y.tests D.index {D.c}

/-- Nearness on auxiliary regular points which are regular also in the ambient space. -/
abbrev common (A : TargetLevi V Y) : Filter Y.tests.Index :=
  regularNear Y.tests D.index {D.c} ⊓ 𝓟 A.W.up.regular

theorem distributions_eq :
    D.distributions = geometricAt Y.tests (regularNear Y.tests D.index {D.c}) := by
  have ho : ∀ s, TwistedSemisimple Y.θ s →
      (s ∈ {s | TwistedSemisimple Y.θ s ∧ D.fibres.Q.value s = D.c} ↔
        D.fibres.Q.value s ∈ ({D.c} : Set D.fibres.T)) :=
    fun s hs => by simp [hs]
  rw [distributions, StableFibres.over,
    stableOver_eq Y D.fibres.Q D.fibres.jordan (D.fibres.reps D.c) ho,
    (stableTests Y.s D.fibres.Q).supported_eq_sum (finite_singleton D.c), iSup_singleton]
  simp only [regularNear, nhdsSet_singleton]
  rfl

theorem projection_mem (δ : Dist Y.tests) : D.projection δ ∈ D.distributions := by
  rw [D.distributions_eq]
  exact (shalikaProjection_represents Y.tests D.index {D.c}).1 ⟨δ, rfl⟩

variable [CharZero F] (A : TargetLevi V Y)

/-- Passing to the regular locus of the ambient auxiliary group does not
enlarge the space of null germs. -/
theorem vanishing_common :
    vanishing Y.tests (D.common A) = vanishing Y.tests (regularNear Y.tests D.index {D.c}) := by
  classical
  apply le_antisymm
  · intro f hf
    have h : ∀ᶠ i in regularNear Y.tests D.index {D.c}, i ∈ A.W.up.regular → Y.tests.eval i f = 0 :=
      eventually_inf_principal.mp hf
    rw [regularNear_singleton] at h ⊢
    obtain ⟨W, hw, ho, hc⟩ := mem_nhds_iff.mp (eventually_comap.mp h)
    obtain ⟨U, hu, hcu, huw⟩ := exists_isClopen_mem_of_isOpen ho hc
    let T := stableTests Y.s D.fibres.Q
    have hz : T.project hu f = 0 := by
      apply StableRestriction.eq_of_eval A.W Y.s Y.coherent Y.central stableSeparation
      intro i
      rw [map_zero]
      refine (T.eval_project hu f i.val).trans ?_
      split
      · next hi => exact hw (huw hi) i.val rfl i.property
      · rfl
    apply eventually_comap.mpr
    filter_upwards [hu.isOpen.mem_nhds hcu] with y hy i hi
    have he := T.eval_project hu f i
    have hi' : T.index i ∈ U := show D.index i ∈ U by rw [hi]; exact hy
    rw [hz, map_zero, ite_eq_left hi'] at he
    exact he.symm
  · exact fun _ hf => Eventually.filter_mono inf_le_left hf

theorem distributions_common : D.distributions = geometricAt Y.tests (D.common A) := by
  rw [D.distributions_eq, geometricAt, geometricAt, D.vanishing_common A]

theorem projection_isGerm : IsGerm Y.tests (D.common A) D.projection := by
  let : FiniteDimensional ℂ (LocalTests Y.tests (regularNear Y.tests D.index {D.c})) := D.finite
  have h := (shalikaProjection_represents Y.tests D.index {D.c}).isGerm
  refine ⟨?_, fun u => (h.2 u).filter_mono inf_le_left⟩
  rw [← D.distributions_common A]
  rintro _ ⟨δ, rfl⟩
  exact D.projection_mem δ

variable {X : SourceSpace F} (I : Dist Y.tests →ₗ[ℂ] Dist X.tests)

/-- Stable orbital representatives of prescribed values on the entire fibre,
linear in the ambient test. -/
theorem exists_interpolant :
    ∃ e : X.tests.Q →ₗ[ℂ] Y.tests.Q,
      (∀ f, ∀ δ ∈ D.distributions, δ (e f) = I δ f) ∧
      ∀ f, ∀ᶠ i in D.common A, Y.tests.eval i (e f) = I (D.projection (Y.tests.eval i)) f := by
  let B := geometricAt Y.tests (D.common A)
  let : FiniteDimensional ℂ (LocalTests Y.tests (D.common A)) := by
    unfold LocalTests
    rw [D.vanishing_common A]
    exact D.finite
  let E : Y.tests.Q →ₗ[ℂ] Module.Dual ℂ B := B.subtype.dualMap.comp (Module.Dual.eval ℂ Y.tests.Q)
  have hs : Function.Surjective E := by
    intro δ
    obtain ⟨u, hu, -⟩ := exists_localRepresentative (D.projection_isGerm A) δ
    exact ⟨u, LinearMap.ext hu⟩
  obtain ⟨s, h⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let Δ := (I.comp B.subtype).dualMap.comp (Module.Dual.eval ℂ X.tests.Q)
  let e := s.comp Δ
  have hval (f) (δ) (hδ : δ ∈ D.distributions) : δ (e f) = I δ f :=
    LinearMap.congr_fun (LinearMap.congr_fun h (Δ f)) ⟨δ, (D.distributions_common A).le hδ⟩
  refine ⟨e, hval, fun f => ?_⟩
  filter_upwards [(D.projection_isGerm A).2 (e f)] with i hi
  exact hi.symm.trans (hval f _ (D.projection_mem _))

/-- The singular identity is equivalent to the germ identity on the common
regular locus for a given stable test. -/
theorem singular_iff (f : X.tests.Q) (u : Y.tests.Q) :
    (∀ δ ∈ D.distributions, δ u = I δ f) ↔
    ∀ᶠ i in D.common A, Y.tests.eval i u = I (D.projection (Y.tests.eval i)) f := by
  constructor
  · intro h
    filter_upwards [(D.projection_isGerm A).2 u] with i hi
    exact hi.symm.trans (h _ (D.projection_mem _))
  · intro h δ hδ
    obtain ⟨e, he, hr⟩ := D.exists_interpolant A I
    have hz : u - e f ∈ vanishing Y.tests (D.common A) := by
      change ∀ᶠ i in D.common A, Y.tests.eval i (u - e f) = 0
      filter_upwards [h, hr f] with i hi he'
      rw [map_sub, hi, he', sub_self]
    have hd := (Submodule.mem_dualAnnihilator δ).mp ((D.distributions_common A).le hδ) _ hz
    rw [map_sub, sub_eq_zero] at hd
    exact hd.trans (he f δ hδ)

end AuxiliaryCentre
end Langlands.Stabilization.Geometric
