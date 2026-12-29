import Langlands.Stabilization.Geometric.LocalSourcePairing

/-! # Geometric distributions at a fixed central character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {H : SourceHeight M}
  (C : SourceCentre M) (E : H.Evaluations)

/-- Project a geometric distribution by testing on compact functions
modulo the centre with the prescribed character. -/
def projectCharacter : arguments E →ₗ[ℂ] Module.Dual ℂ C.compactTests :=
  ((C.orbitals E).classOf.comp C.includeCompact).dualMap.comp (C.form E)

/-- Projected geometric distributions, as functionals on compact tests. -/
abbrev characterGeom := LinearMap.range (C.projectCharacter E)

theorem component_cut (δ : E.dual) (g : C.tests) (x y : HeightImage M.α) :
    C.component E δ y ((C.orbitals E).classOf
      (C.includeCompact (centralCut (twistedHeight M.α) C.Z C.ζ x g))) =
    (centralSaturation (twistedHeight M.α) C.Z id {x}).indicator (1 : HeightImage M.α → ℂ) y *
      C.component E δ y ((C.orbitals E).classOf g) := by
  let D := twistedHeight M.α
  let b : HeightImage M.α → ℂ := (centralSaturation D C.Z id {x}).indicator 1
  change δ.val (M.tests.classOf (D.slice y (acCut D b g.val))) =
    b y * δ.val (M.tests.classOf (D.slice y g.val))
  erw [slice_acCut, map_smul M.tests.classOf, map_smul, smul_eq_mul]

/-- For one geometric distribution, a compact test can reproduce every
height component of the pairing with an almost compact class. -/
theorem compact_components (δ : arguments E) (u : (C.orbitals E).Q) :
    ∃ k : C.compactTests, ∀ y, C.component E ⟨δ.val, δ.property.1⟩ y u =
      C.component E ⟨δ.val, δ.property.1⟩ y ((C.orbitals E).classOf (C.includeCompact k)) := by
  classical
  let d : E.dual := ⟨δ.val, δ.property.1⟩
  let D := twistedHeight M.α
  have step (S : Finset (HeightImage M.α)) (g : C.tests)
      (h : ∀ y, y ∉ S → C.component E d y ((C.orbitals E).classOf g) = 0) :
      ∃ k : C.compactTests, ∀ y, C.component E d y ((C.orbitals E).classOf g) =
        C.component E d y ((C.orbitals E).classOf (C.includeCompact k)) := by
    induction S using Finset.induction_on generalizing g with
    | empty =>
      refine ⟨0, fun y => ?_⟩
      rw [h y (Finset.notMem_empty y), map_zero, map_zero, map_zero]
    | @insert x S _ ih =>
      let k := centralCut D C.Z C.ζ x g
      have h' (y) (hy : y ∉ S) :
          C.component E d y ((C.orbitals E).classOf (g - C.includeCompact k)) = 0 := by
        erw [map_sub (C.orbitals E).classOf, map_sub, C.component_cut E d g x y]
        by_cases he : y = x
        · subst y
          have hx : x ∈ centralSaturation D C.Z id {x} := ⟨1, by simp⟩
          rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul, sub_self]
        · rw [h y (by simp [hy, he]), mul_zero, sub_self]
      obtain ⟨l, hl⟩ := ih _ h'
      refine ⟨l + k, fun y => ?_⟩
      rw [map_add, map_add, map_add, ← hl]
      erw [map_sub (C.orbitals E).classOf, map_sub, sub_add_cancel]
  obtain ⟨g, rfl⟩ := (C.orbitals E).kernel.mkQ_surjective u
  have hs := C.finite_components E δ ((C.orbitals E).classOf g)
  refine step hs.toFinset g fun y hy => ?_
  exact not_not.mp fun h => hy (hs.mem_toFinset.mpr h)

theorem form_eq_zero {δ : arguments E} (h : C.projectCharacter E δ = 0) :
    C.form E δ = 0 := by
  apply LinearMap.ext
  intro u
  obtain ⟨k, hk⟩ := C.compact_components E δ u
  have he : C.form E δ u = C.projectCharacter E δ k := congrArg finsum (funext hk)
  rw [he, h]
  rfl

theorem form_congr {δ d : arguments E} (h : C.projectCharacter E δ = C.projectCharacter E d) :
    C.form E δ = C.form E d := by
  rw [← sub_eq_zero, ← map_sub]
  apply C.form_eq_zero E
  rw [map_sub, h, sub_self]

theorem ker_project_le : LinearMap.ker (C.projectCharacter E) ≤ LinearMap.ker (C.form E) :=
  fun _ h => C.form_eq_zero E h

/-- Factor the pairing through the geometric distributions on compact tests. -/
def extendCharacter : C.characterGeom E →ₗ[ℂ] Module.Dual ℂ (C.orbitals E).Q :=
  ((LinearMap.ker (C.projectCharacter E)).liftQ (C.form E) (C.ker_project_le E)).comp
    (C.projectCharacter E).quotKerEquivRange.symm.toLinearMap

theorem extendCharacter_project (δ : arguments E) :
    C.extendCharacter E ((C.projectCharacter E).rangeRestrict δ) = C.form E δ := by
  let q := C.projectCharacter E
  change (LinearMap.ker q).liftQ (C.form E) (C.ker_project_le E)
    (q.quotKerEquivRange.symm ⟨q δ, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem extendCharacter_compact (d : C.characterGeom E) (k : C.compactTests) :
    C.extendCharacter E d ((C.orbitals E).classOf (C.includeCompact k)) = d.val k := by
  obtain ⟨δ, rfl⟩ := LinearMap.range_eq_top.mp (C.projectCharacter E).range_rangeRestrict d
  rw [C.extendCharacter_project]
  rfl

theorem character_ext {u v : (C.orbitals E).Q}
    (h : ∀ d : C.characterGeom E, C.extendCharacter E d u = C.extendCharacter E d v) : u = v := by
  refine C.form_ext E fun δ => ?_
  rw [← C.extendCharacter_project E δ, h]

end Langlands.Stabilization.Geometric.SourceCentre
