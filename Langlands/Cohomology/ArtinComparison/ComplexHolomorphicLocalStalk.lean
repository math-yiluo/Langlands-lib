import Langlands.Cohomology.ArtinComparison.AnalyticAlgebraFibres
import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import StacksFrontier.Topology.Sheaves.Functors.Module.SemilinearStalk

/-! # Local rings of holomorphic germs -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite TopologicalSpace
open scoped Topology

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))}

private theorem isUnit_germ_of_value_ne_zero
    {x : complexPoints Y} {U : Opens (complexPoints Y)} (hx : x ∈ U)
    (a : complexHolomorphicSections Y U) (ha : a.1 ⟨x, hx⟩ ≠ 0) :
    IsUnit ((complexHolomorphicPresheaf Y).germ U x hx a) := by
  obtain ⟨g, hg, he⟩ := a.2 ⟨x, hx⟩
  have hgx : g x ≠ 0 := (Filter.Eventually.self_of_nhds he hx) ▸ ha
  have hNonzero : ∀ᶠ z in 𝓝 x, ∃ hz : z ∈ U, a.1 ⟨z, hz⟩ ≠ 0 := by
    filter_upwards [hg.continuousAt.eventually_ne hgx, U.isOpen.mem_nhds hx, he] with z hgz hz h
    exact ⟨hz, h hz ▸ hgz⟩
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.mp hNonzero
  let V : Opens (complexPoints Y) := ⟨W, hWopen⟩
  let i : V ⟶ U := homOfLE fun z hz => (hWU hz).choose
  let aV := complexHolomorphicRestrict i a
  have haV (z : V) : aV.1 z ≠ 0 := (hWU z.2).choose_spec
  let b : complexHolomorphicSections Y V := ⟨fun z => (aV.1 z)⁻¹, by
    intro z
    obtain ⟨f, hf, he⟩ := aV.2 z
    have hfz : f z.1 ≠ 0 := (Filter.Eventually.self_of_nhds he z.2) ▸ haV z
    exact ⟨Inv.inv ∘ f, hf.comp (analyticAt_inv hfz),
      he.mono fun w h hw => congrArg Inv.inv (h hw)⟩⟩
  have hab : aV * b = 1 := by
    apply Subtype.ext
    funext z
    exact mul_inv_cancel₀ (haV z)
  have hres : (complexHolomorphicPresheaf Y).germ V x hxW aV =
      (complexHolomorphicPresheaf Y).germ U x hx a :=
    (complexHolomorphicPresheaf Y).germ_res_apply i x hxW a
  refine isUnit_iff_exists_inv.mpr ⟨(complexHolomorphicPresheaf Y).germ V x hxW b, ?_⟩
  rw [← hres]
  let germ : complexHolomorphicSections Y V →+* (complexHolomorphicPresheaf Y).stalk x :=
    ((complexHolomorphicPresheaf Y).germ V x hxW).hom
  change germ aV * germ b = 1
  rw [← map_mul, hab, map_one]

/-- A germ is a unit if and only if its value at the base point is nonzero. -/
theorem isUnit_complexHolomorphicStalk_iff
    {x : complexPoints Y} (a : (complexHolomorphicPresheaf Y).stalk x) :
    IsUnit a ↔ complexHolomorphicStalkEvaluate x a ≠ 0 := by
  refine ⟨fun ha => isUnit_iff_ne_zero.mp (ha.map (complexHolomorphicStalkEvaluate x).hom), ?_⟩
  obtain ⟨U, hx, s, rfl⟩ := (complexHolomorphicPresheaf Y).exists_germ_eq a
  erw [complexHolomorphicStalkEvaluate_germ hx (show complexHolomorphicSections Y U from s)]
  exact isUnit_germ_of_value_ne_zero hx s

theorem complexHolomorphicStalk_isLocalRing (x : complexPoints Y) :
    IsLocalRing ((complexHolomorphicPresheaf Y).stalk x) := by
  have : IsLocalHom (complexHolomorphicStalkEvaluate x).hom :=
    ⟨fun a ha => (isUnit_complexHolomorphicStalk_iff a).mpr (isUnit_iff_ne_zero.mp ha)⟩
  exact (complexHolomorphicStalkEvaluate x).hom.domain_isLocalRing

/-- The scalar ring of the stalk of a holomorphic module is local. -/
def ComplexHolomorphicStalkIsLocalStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) (x : complexPoints Y),
    IsLocalRing ((complexHolomorphicRings Y).presheaf.stalk x)

theorem complexHolomorphicStalkIsLocal : ComplexHolomorphicStalkIsLocalStatement := by
  intro Y x
  have := complexHolomorphicStalk_isLocalRing x
  exact (SemilinearStalk.commStalkRingEquiv (complexHolomorphicPresheaf Y) x).symm.isLocalRing

end Langlands.Cohomology.ArtinComparison
