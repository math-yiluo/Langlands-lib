import Langlands.Representation.CuspidalInduction.CoverAlmostFG
import Langlands.Representation.CuspidalInduction.Averages
import Langlands.Representation.CuspidalInduction.RankZero
import Langlands.Representation.CuspidalInduction.CompactModulo
import Langlands.Representation.OrbitSpan

/-! Central support of averaged orbits over arbitrary coefficient fields.
We use the finite type central image, allowing a proper field extension. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.ZCompact
variable {κ G E V : Type*} [Field κ] [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [AddCommGroup V] [Module κ V] {π : Representation κ E V}

theorem finite_compact_orbit (smooth : IsSmooth π) (v : V) {C : Set E} (hc : IsCompact C) :
    ((fun g => π g v) '' C).Finite :=
  finite_orbit_image π (smooth v) hc

theorem CompactModulo.bounded {Z : Subgroup E} {f : E → V}
    (h : CompactModulo Z (Function.support f)) : BoundedMod Z f := by
  obtain ⟨C,cp,b⟩ := h
  refine ⟨QuotientGroup.mk '' C,cp.image QuotientGroup.continuous_mk,?_⟩
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨a,ha,z,hz,rfl⟩ := b hg
  exact ⟨a,ha,QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hz)⟩

def CentralSupport (B : CompactOpenData κ E) (smooth : IsSmooth π) (v : V) : Prop :=
  CompactModulo (Subgroup.center E) (Function.support (fun e => B.avg smooth (π e v)))

theorem finite_of_support (B : CompactOpenData κ E) (smooth : IsSmooth π)
    (irr : π.IsIrreducible) (fg : AlmostFG (Subgroup.center E))
    {v : V} (nv : v ≠ 0) (bound : CentralSupport B smooth v) :
    FiniteDimensional κ (fixedVectors π B.H) :=
  finite_fixed_of_average π smooth irr (Subgroup.center E) le_rfl fg B.H B.compact B.units v
    (span_range_orbit_eq_top irr nv) (CompactModulo.bounded bound)

theorem admissible_at [T2Space E] {q : E →* G} (ext : Extension q)
    (fg : AlmostFG (Subgroup.center G)) (B : CompactOpenData κ E)
    (smooth : IsSmooth π) (irr : π.IsIrreducible) (bound : ∀ v, CentralSupport B smooth v) :
    FiniteDimensional κ (fixedVectors π B.H) := by
  let _ := irreducible_nontrivial irr
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  exact finite_of_support B smooth irr (almostFG_center ext fg) hv (bound v)

end CuspidalInduction.Cover
