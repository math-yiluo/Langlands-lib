import Langlands.Endoscopy.GeometricTransfer.ArchTraceOrbits
import Langlands.Endoscopy.MW.KStable
import Langlands.GroupScheme.IntegralModel

/-! # Stable semisimple classes and their rational orbit covers -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Langlands.Stabilization.Geometric
open scoped SimultaneousTransfer.PointInstances

universe u
section Chart
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {p q : rationalPoints G}

/-- Semisimple points satisfying (st1) with respect to the given point. -/
def stableClassInChart (θ : G ≅ G) (p : rationalPoints G) : Set (rationalPoints G) :=
  {q | TwistedSemisimple θ q ∧ MW.StableInChart θ p q}

theorem geometric_chart_iff : geometricConjugate θ p q ↔
    ∃ y : MW.GeometricPoints G,
      G.constantPoint p _ = MW.twistedAction θ y (G.constantPoint q _) := by
  let b := toAlgebraicClosure F
  let e := baseChangeBasePointsEquiv b G
  let α := (GroupScheme.baseChange b).mapIso θ
  have he (s : rationalPoints G) : e (baseChangeBasePoint b G s) = G.constantPoint s _ :=
    e.apply_symm_apply _
  have hm (x) : e (x ≫ α.hom.hom.hom) = e x ≫ θ.hom.hom.hom :=
    baseChangeBasePointsEquiv_comp b θ.hom x
  have h (x) : (rationalTwist α).conj x (baseChangeBasePoint b G p) = baseChangeBasePoint b G q ↔
      G.constantPoint p _ = MW.twistedAction θ (e x) (G.constantPoint q _) := by
    change x⁻¹ * baseChangeBasePoint b G p * (x ≫ α.hom.hom.hom) = _ ↔ _
    rw [← e.injective.eq_iff, map_mul, map_mul, map_inv, he, he, hm, MW.twistedAction,
      ← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul, mul_assoc]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e x, (h x).mp hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, (h _).mpr ?_⟩
    rwa [MulEquiv.apply_symm_apply]

theorem geometric_of_stable_chart (h : MW.StableInChart θ p q) : geometricConjugate θ p q :=
  geometric_chart_iff.mpr ⟨h.choose, h.choose_spec.1⟩

theorem stable_chart_of_conj (h : (rationalTwist θ).IsConjugate ⊤ p q) :
    MW.StableInChart θ p q := by
  obtain ⟨x, _, rfl⟩ := h
  refine ⟨G.constantPoint x _, ?_, fun σ => ?_⟩
  · change _ = MW.twistedAction θ _ (G.constantPoint (x⁻¹ * p * (x ≫ θ.hom.hom.hom)) _)
    rw [MW.twistedAction, constantPoint_mul, constantPoint_mul, constantPoint_inv,
      ← constantPoint_comp, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  · rw [G.constantPoint_naturality, mul_inv_cancel]
    exact Subgroup.one_mem _

theorem stable_chart_iff_of_isAlgClosed [IsAlgClosed F] :
    MW.StableInChart θ p q ↔ geometricConjugate θ p q := by
  refine ⟨geometric_of_stable_chart, fun h => ?_⟩
  obtain ⟨y, hy⟩ := geometric_chart_iff.mp h
  refine ⟨y, hy, fun σ => ?_⟩
  have hσ : σ = 1 := by
    apply AlgEquiv.ext
    intro a
    obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := F) (K := AlgebraicClosure F)).surjective a
    exact σ.commutes x
  rw [hσ, show galArrow (1 : Field.absoluteGaloisGroup F) = 𝟙 _ from
    GaloisCocycle.arrow_one _ _, Category.id_comp, mul_inv_cancel]
  exact Subgroup.one_mem _

end Chart

variable {F : Type u} [RCLike F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {U V : Set (rationalPoints G)}

/-- A subset can miss all chosen representatives even when it meets every
orbit. Choose new representatives inside the subset. -/
def OrbitRepresentatives.restrict (R : OrbitRepresentatives θ U)
    (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder θ) (h : V ⊆ U) :
    OrbitRepresentatives θ V := by
  classical
  let B := {r ∈ R.reps | ∃ s ∈ V, (rationalTwist θ).IsConjugate ⊤ r s}
  have : Finite B := (R.finite.subset (show B ⊆ R.reps from fun _ hr => hr.1)).to_subtype
  choose a ha' x _ hx using fun r : B => r.prop.2
  refine Classical.choice (OrbitRepresentatives.ofSemisimple hG ha
    (fun s hs => R.semisimple s (h hs)) (finite_range a) (range_subset_iff.mpr ha') ?_)
  intro s hs
  obtain ⟨r, hr, g, hg, he⟩ := R.covers s (h hs)
  let i : B := ⟨r, hr, s, hs, g, hg, he⟩
  refine ⟨a i, mem_range_self _, (x i)⁻¹ * g, trivial, ?_⟩
  rw [← hx i, ← TwistedSpace.conj_mul, mul_inv_cancel_left]
  exact he

/-- A geometric presentation is a finite union of (st1) semisimple classes,
possibly with repetitions in the presentation. -/
theorem TraceClasses.stable_union (C : TraceClasses θ U) :
    U = ⋃ r ∈ C.orbits.reps, stableClassInChart θ r := by
  ext s
  rw [mem_iUnion₂]
  constructor
  · intro hs
    obtain ⟨r, hr, he⟩ := C.orbits.covers s hs
    exact ⟨r, hr, C.orbits.semisimple s hs, stable_chart_of_conj he⟩
  · rintro ⟨r, hr, hs, he⟩
    have h := (C.mem_iff r (C.orbits.semisimple r (C.orbits.inside hr))).mp (C.orbits.inside hr)
    rw [(C.eq_iff (C.orbits.semisimple r (C.orbits.inside hr)) hs).mpr
      (geometric_of_stable_chart he)] at h
    exact (C.mem_iff s hs).mpr h

/-- Finite rational representatives over one stable semisimple class. -/
def stableChartRepresentatives (hG : IsConnectedReductive G) (ha : FiniteGeometricOuterOrder θ)
    (p : rationalPoints G) (hp : TwistedSemisimple θ p) :
    OrbitRepresentatives θ (stableClassInChart θ p) :=
  (geometricRepresentatives hG ha p hp).restrict hG ha
    fun _ h => mem_geometricClass_iff.mpr (geometric_of_stable_chart h.2)

end Langlands.Endoscopy.GeometricTransfer
