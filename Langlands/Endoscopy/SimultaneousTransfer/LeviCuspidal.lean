import Langlands.Endoscopy.SimultaneousTransfer.TowerCriterion
import Mathlib.RepresentationTheory.Invariants

/-! # Weyl stability before taking invariants on a cuspidal Levi piece -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.LeviTowers
open Langlands.GroupScheme
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  (A : Z.LeviTowers) (p : Z.Proper) (coh : Z.X.D.Coherent) (d : DescentLaws.{u})

/-- Cuspidality with respect to all listed deeper source Levis, before
imposing invariance under the ambient Weyl group of this Levi. -/
def jointKernel : Submodule ℂ (Z.M p).tests.Q :=
  ⨅ k, LinearMap.ker ((A.embedding p k).constant d)

include coh in
/-- Nonvanishing of a cuspidal class on a common row excludes all deeper
Levis even after conjugation by the rational points of this Levi. -/
theorem interior_of_cuspidal {x : (Z.M p).tests.Q} (hx : x ∈ A.jointKernel p d)
    (q : (Z.sourceLevi p).L.regular) (ne : (Z.M p).tests.eval q.val x ≠ 0) :
    A.interior p q := by
  intro k s m he
  let L := Z.sourceLevi p
  let n : L.rationalNormalizer := ⟨L.L.chart.i m, L.levi_mem m⟩
  have hr : ((L.normalizerChart n).row q).val = (A.embedding p k).L.ambient s := by
    apply Subtype.ext
    apply L.L.j_injective
    rw [← he, L.L.j_conj]
    exact ((L.normalizerChart n).ambient q).symm
  have hz : (A.embedding p k).constant d x = 0 := (Submodule.mem_iInf _).mp hx k
  have hi := SourceLevi.Normalizer.inner_eval L coh (L.normalizerChart n) m rfl q x
  rw [hr, ← (A.embedding p k).eval d, hz, map_zero] at hi
  exact mul_ne_zero (Units.ne_zero _) ne hi.symm

variable {A p} (C : A.SourceCharts) (ss : LeviSemisimpleDescentStatement.{u}) (hp : p ∈ A.reps)

include C ss hp in
/-- A further constant term still vanishes after an arbitrary Weyl change.
It suffices to test on rows regular in the ambient group. -/
theorem SourceCharts.weyl_preserves (w : (Z.sourceLevi p).Weyl)
    {x : (Z.M p).tests.Q} (hx : x ∈ A.jointKernel p d) :
    (Z.sourceLevi p).weylAction coh w x ∈ A.jointKernel p d := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  refine (Submodule.mem_iInf _).mpr fun k => ?_
  let B := (Z.sourceLevi p).normalizerChart n
  change (A.embedding p k).constant d (B.act coh x) = 0
  obtain ⟨D, nested, high⟩ := (C.incidence ss coh).successive p hp k
  apply SourceRestriction.eq_of_eval (L := D) (A.source p k).d d.separation
  intro q
  let y : (Z.sourceLevi p).L.regular := ⟨nested.intermediate q, nested.upper q⟩
  have h : (Z.M p).tests.eval (B.row y).val x = 0 := by
    by_contra ne
    have hi := A.interior_of_cuspidal p coh d hx (B.row y) ne
    obtain ⟨r, hr, s, g, hg⟩ := high q
    apply (C.separation ss p hp).other (B.row y) hi r (Or.inl hr) s (n.val⁻¹ * g⁻¹)
    have hy : (Z.sourceLevi p).L.ambient y = D.ambient q := nested.ambient q
    rw [TwistedSpace.conj_mul, ← B.ambient, ← TwistedSpace.conj_mul _ n.val n.val⁻¹, mul_inv_cancel,
      TwistedSpace.conj_one, hy, ← hg, ← TwistedSpace.conj_mul, mul_inv_cancel,
      TwistedSpace.conj_one]
  have e : (A.source p k).tests.eval q.val ((A.embedding p k).constant d (B.act coh x)) =
      (Z.M p).tests.eval y.val (B.act coh x) := (A.embedding p k).eval d ⟨_, nested.regular q⟩ _
  rw [map_zero, e, B.eval, h, mul_zero]

variable (p A) in
/-- The grading at a source label uses precisely the fixed part of this kernel. -/
theorem mem_chartCusp (x : (Z.M p).tests.Q) :
    x ∈ (A.chartGrading coh d).cusp p ↔ x ∈ A.jointKernel p d ∧
      ∀ w, (Z.sourceLevi p).weylAction coh w x = x := by
  refine and_congr Iff.rfl ⟨fun h w => h _ ⟨w, rfl⟩, ?_⟩
  rintro h _ ⟨w, rfl⟩
  exact h w

namespace SourceCharts

local notation "K" => A.jointKernel p d
local notation "W" => SourceLevi.Weyl (Z.sourceLevi p)
local notation "U" => SourceLevi.weylAction (Z.sourceLevi p) coh

/-- Restrict the rational Weyl action to the cuspidal joint kernel. -/
def cuspAction : Representation ℂ W K where
  toFun w := ((U) w).toLinearMap.restrict fun _ hx => C.weyl_preserves coh d ss hp w hx
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (U) 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (U) (g * h) x.val = (U) g ((U) h x.val)
    rw [map_mul]
    rfl

local notation "ρ" => C.cuspAction coh d ss hp

theorem cuspAction_apply (w : W) (x : K) :
    ((ρ) w x).val = (U) w x.val := rfl

theorem fixed_iff (x : K) :
    x ∈ (ρ).invariants ↔ x.val ∈ (A.chartGrading coh d).cusp p := by
  rw [mem_chartCusp]
  exact ⟨fun h => ⟨x.property, fun w => congrArg Subtype.val (h w)⟩,
    fun h w => Subtype.ext (h.2 w)⟩

/-- Weyl averaging from the joint kernel onto the graded source piece. -/
def projectCusp : K →ₗ[ℂ] (A.chartGrading coh d).cusp p := by
  let : Fintype W := Fintype.ofFinite _
  let : Invertible (Fintype.card W : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  refine ((K).subtype.comp (ρ).averageMap).codRestrict _ fun x => ?_
  exact (C.fixed_iff coh d ss hp _).mp ((ρ).averageMap_invariant x)

theorem projectCusp_eq (x : K) (hx : x.val ∈ (A.chartGrading coh d).cusp p) :
    (C.projectCusp coh d ss hp x).val = x.val := by
  let : Fintype W := Fintype.ofFinite _
  let : Invertible (Fintype.card W : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  exact congrArg Subtype.val ((ρ).averageMap_id x ((C.fixed_iff coh d ss hp x).mpr hx))

theorem projectCusp_surjective : Function.Surjective (C.projectCusp coh d ss hp) := by
  intro x
  obtain ⟨hx, _⟩ := (A.mem_chartCusp p coh d x.val).mp x.property
  exact ⟨⟨x.val, hx⟩, Subtype.ext (C.projectCusp_eq coh d ss hp ⟨x.val, hx⟩ x.property)⟩

end SourceCharts

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.LeviTowers
