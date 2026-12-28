import Langlands.Endoscopy.SimultaneousTransfer.EllipticKernel
import Langlands.Endoscopy.SimultaneousTransfer.StableNeighborhood

/-! # Elliptic support downstairs for stable classes upstairs -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Y V : StableSpace F} (ss : LeviSemisimpleDescentStatement.{u}) (d : DescentLaws.{u})

namespace TargetLevi
variable (W : TargetLevi Y V)

include ss in
/-- Meeting the downstairs chart up to rational conjugacy suffices to
meet the upstairs chart up to geometric conjugacy and central translation. -/
theorem not_avoids_of_project (p : Regular Y.φ) (m : rationalPoints Y.H)
    (z : rationalPoints V.H)
    (hz : W.W.down.chart.j z = (rationalTwist Y.θ).conj m (Y.E.project p.val)) :
    ¬ W.avoids p := by
  obtain ⟨a, ha⟩ := Y.E.project_surjective m
  obtain ⟨b, hb⟩ := V.E.project_surjective z
  let q := (rationalTwist Y.φ).conj a p.val
  have he : Y.E.project (W.W.up.chart.j b) = Y.E.project q := by
    rw [W.W.project, hb, hz, Y.E.project_conj, ha]
  have hm : W.W.up.chart.j b * q⁻¹ ∈ Y.E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, he, map_inv, mul_inv_cancel]
  rw [Y.E.project_ker] at hm
  obtain ⟨c, hc⟩ := hm
  have ht : W.W.up.chart.j b = Y.E.includeCenter c * q := by
    rw [hc, inv_mul_cancel_right]
  have hr : Nonempty (RegularModel Y.φ (W.W.up.chart.j b)) := by
    rw [ht]
    obtain ⟨R⟩ := p.property
    exact ⟨Y.E.regularTranslate c (R.transport (Y.J.innerIso a) (adjointAt_conj _ _ _))⟩
  have hreg := W.W.up.regular_of_ambient b (ss _ _ _ _ W.W.up b hr) hr
  intro hv
  apply hv ⟨⟨b, hreg⟩, hr⟩ c⁻¹
  change geometricConjugate Y.φ (Y.E.includeCenter c⁻¹ * W.W.up.chart.j b) p.val
  rw [ht, map_inv, inv_mul_cancel_left]
  apply geometricConjugate.symm
  apply geometricConjugate_conj
  exact ⟨1, ParabolicChart.conj_one _ _⟩

end TargetLevi

namespace StableSpace
variable (Y) in
/-- Stable classes whose nonzero regular evaluations project to elliptic
points. Regularity of the projection is not required. -/
def elliptic : Submodule ℂ Y.tests.Q :=
  ⨅ q : {q : Regular Y.φ // ¬ EllipticAt Y.θ (Y.E.project q.val)},
    LinearMap.ker (Y.tests.eval q.val)

variable (Y) in
omit [CharZero F] in
theorem mem_elliptic (y : Y.tests.Q) :
    y ∈ Y.elliptic ↔
      ∀ p : Regular Y.φ, Y.tests.eval p y ≠ 0 → EllipticAt Y.θ (Y.E.project p.val) := by
  simp only [elliptic, Submodule.mem_iInf, LinearMap.mem_ker]
  exact ⟨fun h p hn => Classical.byContradiction fun he => hn (h ⟨p, he⟩),
    fun h p => Classical.byContradiction fun hn => p.property (h p.val hn)⟩

variable (Y) in
/-- Coverage by the downstairs charts is sufficient. -/
def Covers {I : Type w} (N : I → StableSpace F) (L : ∀ i, TargetLevi Y (N i)) : Prop :=
  ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.H, ¬ IsCentral χ →
    (∃ y, χ ≫ (adjointAt Y.θ y).hom = χ) →
    ∃ i, ∃ m : rationalPoints Y.H, (L i).W.down.Defines (χ ≫ (Y.H.innerIso m).inv)

variable {I : Type w} {N : I → StableSpace F} {L : ∀ i, TargetLevi Y (N i)}

include ss in
theorem Covers.le_elliptic (h : Y.Covers N L) :
    (⨅ i, LinearMap.ker ((L i).restrict d)) ≤ Y.elliptic := by
  intro y hy
  apply (Y.mem_elliptic y).mpr
  intro p hn χ hχ
  by_contra hc
  obtain ⟨i, m, hm⟩ := h χ hc ⟨_, hχ⟩
  let e := Y.H.innerIso m
  let z := (rationalTwist Y.θ).conj m (Y.E.project p.val)
  have he : (χ ≫ e.inv) ≫ (adjointAt Y.θ z).hom = χ ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, adjointAt_conj]
    simp only [e, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, hχ]
  obtain ⟨x, hx⟩ := ((L i).W.down.mem_chart_iff hm z).mpr he
  have hz : (L i).restrict d y = 0 := (Submodule.mem_iInf _).mp hy i
  exact (L i).not_avoids_of_project ss p m x hx ((L i).avoids_of_ne d y hz p hn)

theorem restrict_elliptic (W : TargetLevi Y V) (hp : W.W.down.IsProper)
    {y : Y.tests.Q} (hy : y ∈ Y.elliptic) : W.restrict d y = 0 := by
  apply StableRestriction.eq_of_eval W.W V.s V.coherent V.central d.stableSeparation
  intro q
  rw [W.eval, map_zero]
  by_contra hn
  have h := (Y.mem_elliptic y).mp hy (W.W.up.ambient q) hn
  change EllipticAt Y.θ (Y.E.project (W.W.up.chart.j q.val.val)) at h
  rw [W.W.project] at h
  exact W.W.down.not_elliptic hp _ h

include ss in
theorem Covers.kernel_eq (h : Y.Covers N L) (hp : ∀ i, (L i).W.down.IsProper) :
    (⨅ i, LinearMap.ker ((L i).restrict d)) = Y.elliptic := by
  refine le_antisymm (h.le_elliptic ss d) ?_
  intro y hy
  exact (Submodule.mem_iInf _).mpr fun i => restrict_elliptic d (L i) (hp i) hy

end StableSpace

namespace LocalFamily
variable {Z : LocalFamily.{u,w} F}

theorem stableCuspidal_of_elliptic (e : Z.Ell)
    (hr : ∀ r, (Z.targetLevi e r).W.down.IsProper)
    (hi : ∀ r, (Z.other e r).W.down.IsProper)
    {y : (Z.upper e).tests.Q} (hy : y ∈ (Z.upper e).elliptic) :
    y ∈ (Z.diagram d).stableCuspidal e :=
  ⟨(Submodule.mem_iInf _).mpr fun r =>
    StableSpace.restrict_elliptic d (Z.targetLevi e r) (hr r) hy,
    (Submodule.mem_iInf _).mpr fun r =>
    StableSpace.restrict_elliptic d (Z.other e r) (hi r) hy⟩

end LocalFamily

end Langlands.Endoscopy.SimultaneousTransfer
