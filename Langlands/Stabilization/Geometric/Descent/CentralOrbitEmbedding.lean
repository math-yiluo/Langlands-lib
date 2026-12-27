import Langlands.Group.OpenHomLeftQuotient
import Langlands.Stabilization.Geometric.UnipotentComponentMeasures
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Changing the acting subgroup by central correction -/

noncomputable section

open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

variable {H G : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous embedding in the algebraic sense whose image meets every
coset of the full centre. -/
structure CentralOrbitEmbedding (H G : Type*) [Group H] [TopologicalSpace H]
    [Group G] [TopologicalSpace G] where
  hom : H →* G
  injective : Function.Injective hom
  continuous : Continuous hom
  cover : ∀ x : G, ∃ z ∈ Subgroup.center G, ∃ h, hom h = x * z

namespace CentralOrbitEmbedding

variable (f g : CentralOrbitEmbedding H G)

/-- The induced map to the quotient by the centre. -/
def project : H →* G ⧸ Subgroup.center G := (QuotientGroup.mk' _).comp f.hom

omit [IsTopologicalGroup H] [IsTopologicalGroup G] in
theorem surjective : Function.Surjective f.project := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨z, hz, b, hb⟩ := f.cover a
  exact ⟨b, (QuotientGroup.mk'_eq_mk' _).mpr ⟨z⁻¹, (Subgroup.center G).inv_mem hz,
    by rw [hb, mul_inv_cancel_right]⟩⟩

/-- Ordinary orbit space of a point. -/
abbrev Space (x : H) := LeftQuotient (twistedCentralizer (MonoidHom.id H) x)

/-- The quotient of the adjoint group by the image of the actual centralizer. -/
abbrev Model (a : G) := LeftQuotient ((twistedCentralizer (MonoidHom.id G) a).map
  (QuotientGroup.mk' (Subgroup.center G)))

omit [IsTopologicalGroup H] [IsTopologicalGroup G] in
theorem comap {x : H} {a : G} (ha : f.hom x = a) :
    twistedCentralizer (MonoidHom.id H) x =
      ((twistedCentralizer (MonoidHom.id G) a).map (QuotientGroup.mk' (Subgroup.center G))).comap
        f.project := by
  have hc : (QuotientGroup.mk' (Subgroup.center G)).ker ≤ twistedCentralizer (MonoidHom.id G) a := by
    rw [QuotientGroup.ker_mk', twistedCentralizer_id]
    intro t ht
    exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp ht a).symm
  rw [project, ← Subgroup.comap_comap, Subgroup.comap_map_eq_self hc, ← ha,
    twistedCentralizer_id, twistedCentralizer_id]
  ext t
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, f.injective.eq_iff]

variable [SigmaCompactSpace H] [LocallyCompactSpace G] [T2Space G]

/-- The orbit space through the projected centralizer. -/
def model {x : H} {a : G} (ha : f.hom x = a) : Space x ≃ₜ Model a := by
  have : IsClosed (Subgroup.center G : Set G) := by
    have he : (Subgroup.center G : Set G) = ⋂ t : G, {z | t * z = z * t} := by
      ext z
      simp [Subgroup.mem_center_iff]
    rw [he]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have hc : Continuous f.project := QuotientGroup.continuous_mk.comp f.continuous
  refine leftQuotientHomeomorphOfOpenHom _ _ _ (f.comap ha) hc
    (f.project.isOpenMap_of_sigmaCompact f.surjective hc) ?_
  intro y
  obtain ⟨b, rfl⟩ := f.surjective y
  refine ⟨b, ?_⟩
  rw [mul_inv_cancel]
  exact Subgroup.one_mem _

/-- Compare two parametrizations of the very same ambient orbit. -/
def change {x y : H} (he : f.hom x = g.hom y) : Space x ≃ₜ Space y :=
  (f.model he).trans (g.model (x := y) rfl).symm

variable {f g} {x y : H} (he : f.hom x = g.hom y)

theorem change_mk {b c : H} (h : f.project b = g.project c) :
    f.change g he (Quotient.mk _ b) = Quotient.mk _ c := by
  apply (g.model (x := y) rfl).injective
  rw [change, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  exact congrArg (Quotient.mk _) h

theorem change_right {b c : H} (h : f.project b = g.project c) (p : Space x) :
    f.change g he (rightTranslate _ b p) = rightTranslate _ c (f.change g he p) := by
  induction p using Quotient.inductionOn with
  | h a =>
    obtain ⟨d, hd⟩ := g.surjective (f.project a)
    rw [rightTranslate_mk, change_mk he hd.symm, rightTranslate_mk]
    apply change_mk
    rw [map_mul, map_mul, hd, h]

theorem change_point (p : Space x) :
    g.hom (twistedOrbitFunction (MonoidHom.id H) y id (f.change g he p)) =
      f.hom (twistedOrbitFunction (MonoidHom.id H) x id p) := by
  induction p using Quotient.inductionOn with
  | h a =>
    obtain ⟨z, hz, b, hb⟩ := g.cover (f.hom a)
    have ht : f.project a = g.project b := (QuotientGroup.mk'_eq_mk' _).mpr ⟨z, hz, hb.symm⟩
    rw [change_mk he ht]
    change g.hom (b⁻¹ * y * b) = f.hom (a⁻¹ * x * a)
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, ← he, hb, mul_inv_rev]
    simp only [mul_assoc]
    rw [← mul_assoc (f.hom x), ← mul_assoc (f.hom a)⁻¹,
      Subgroup.mem_center_iff.mp hz, inv_mul_cancel_left]

open Langlands.Induction

/-- The quotient measure in the second parametrization, with its original scale. -/
def push (m : OrbitalLift.QuotientMeasure x) : OrbitalLift.QuotientMeasure y := by
  let θ := MonoidHom.id H
  letI := borel (Space x)
  have : BorelSpace (Space x) := ⟨rfl⟩
  letI := borel (Space y)
  have : BorelSpace (Space y) := ⟨rfl⟩
  let e := f.change g he
  refine ⟨m.ν.map e, (Measure.map_ne_zero_iff e.measurable.aemeasurable).mpr m.nonzero,
    (Measure.Regular.map_iff e).mpr m.regular, ?_⟩
  intro c
  obtain ⟨b, h⟩ := f.surjective (g.project c)
  have hc : Continuous (quotientRight (twistedCentralizer θ y) c) :=
    (continuous_id.mul_const c).quotient_map' _
  refine ⟨hc.measurable, ?_⟩
  have heq : quotientRight (twistedCentralizer θ y) c ∘ e =
      e ∘ quotientRight (twistedCentralizer θ x) b := by
    funext p
    exact (change_right he h p).symm
  rw [Measure.map_map hc.measurable e.measurable, heq, ← Measure.map_map e.measurable
    (m.invariant b).measurable, (m.invariant b).map_eq]

end CentralOrbitEmbedding
end Langlands.Stabilization.Geometric.Descent
