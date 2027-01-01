import Langlands.Stabilization.Geometric.LocalAuxiliaryCompact
import Langlands.Stabilization.Geometric.LocalStablePairing

/-! # Projected stable distributions with the full auxiliary character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Classical Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local HarishChandraSchwartz TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}
  {B A : Type} [AddCommGroup B] [AddCommGroup A]
  {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) A}
  (C : FullCentre Y) (h : H.HeightComparison D)

theorem saturation_iff (h : H.FullHeight D) (p q : rationalPoints Y.J) :
    D.height q ∈ centralSaturation D C.lifts id {D.height p} ↔
      H.chart.height q ∈ centralSaturation H.chart C.lifts id {H.chart.height p} := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change H.chart.height q + H.chart.linear (Additive.ofMul z.val) = H.chart.height p
    rw [← height_mul_left, h.same]
    refine ⟨1, ?_⟩
    rw [map_one, one_mul, height_mul_left]
    exact hz
  · rintro ⟨z, hz⟩
    have he : H.chart.height (z.val * q) = H.chart.height p := by
      rw [height_mul_left]
      exact hz
    obtain ⟨c, hc⟩ := (h.same _ _).mp he
    have hk : Y.E.includeCenter c ∈ Y.E.project.ker := by
      rw [Y.S.action.kernel]
      exact ⟨c, rfl⟩
    let w : C.lifts := ⟨Y.E.includeCenter c, by
      change Y.E.project (Y.E.includeCenter c) ∈ C.Z
      rw [MonoidHom.mem_ker.mp hk]
      exact C.Z.one_mem⟩
    refine ⟨w * z, ?_⟩
    change D.height q + D.linear (Additive.ofMul (Y.E.includeCenter c * z.val)) = D.height p
    rw [← height_mul_left, mul_assoc, hc]

include h in
/-- A projected orbit of heights is a finite union of full height orbits. -/
theorem saturation_finite_iff (x : B) :
    ∃ s : Set A, s.Finite ∧ ∀ q, D.height q ∈ centralSaturation D C.lifts id s ↔
      H.chart.height q ∈ centralSaturation H.chart C.lifts id {x} := by
  obtain ⟨s, hs, hiff⟩ := h.saturation x
  refine ⟨s, hs, fun q => ?_⟩
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change H.chart.height q + H.chart.linear (Additive.ofMul z.val) = x
    rw [← height_mul_left, hiff]
    refine ⟨1, ?_⟩
    rw [map_one, one_mul, height_mul_left]
    exact hz
  · rintro ⟨z, hz⟩
    have he : H.chart.height (z.val * q) = x := by
      rw [height_mul_left]
      exact hz
    obtain ⟨c, hc⟩ := (hiff _).mp he
    have hk : Y.E.includeCenter c ∈ Y.E.project.ker := by
      rw [Y.S.action.kernel]
      exact ⟨c, rfl⟩
    let w : C.lifts := ⟨Y.E.includeCenter c, by
      change Y.E.project (Y.E.includeCenter c) ∈ C.Z
      rw [MonoidHom.mem_ker.mp hk]
      exact C.Z.one_mem⟩
    refine ⟨w * z, ?_⟩
    change D.height q + D.linear (Additive.ofMul (Y.E.includeCenter c * z.val)) ∈ s
    rw [← height_mul_left, mul_assoc]
    exact hc

variable [TotallyDisconnectedSpace (rationalPoints Y.J)]

include h in
theorem compact_cut (x : B) (g : C.tests D) :
    ∃ k : centralCompact D C.lifts C.ζ, ∀ q, k.val.val q =
      (centralSaturation H.chart C.lifts id {x}).indicator (1 : B → ℂ) (H.chart.height q) *
        g.val.val q := by
  obtain ⟨s, hs, he⟩ := C.saturation_finite_iff h x
  let S := centralSaturation D C.lifts id s
  let k := acCut D (S.indicator 1) g.val
  have hk : k ∈ centralCompact D C.lifts C.ζ := by
    refine mem_centralCompact.mpr ⟨acCut_mem_centralAc D C.lifts C.ζ _
      (isCentralInvariant_indicator D C.lifts (add_mem_centralSaturation_iff D C.lifts id s))
        g.property, ?_⟩
    have ht : IsCompact (⋃ a ∈ s, tsupport g.val.val ∩ D.height ⁻¹' {a}) :=
      hs.isCompact_biUnion fun a _ => isCompact_tsupport_inter_heightFibre D g.val a
    refine ⟨_, ht, fun q hq => ?_⟩
    have hq' : q ∈ tsupport (fun p => S.indicator (1 : A → ℂ) (D.height p) * g.val.val p) := hq
    have hcl : IsClosed (D.height ⁻¹' S) :=
      ⟨(D.loc.comp (D.origin + ·)) Sᶜ⟩
    have sub : Function.support (fun p => S.indicator (1 : A → ℂ) (D.height p)) ⊆
        D.height ⁻¹' S := fun p hp =>
      show D.height p ∈ S from Set.mem_of_indicator_ne_zero
        (show S.indicator (1 : A → ℂ) (D.height p) ≠ 0 from hp)
    have mem : D.height q ∈ S := closure_minimal sub hcl (tsupport_mul_subset_left hq')
    obtain ⟨z, hz⟩ := mem
    refine ⟨(z⁻¹ : C.lifts).val, (z⁻¹ : C.lifts).property, z.val * q,
      mem_iUnion₂.mpr ⟨_, hz, mul_mem_tsupport (mem_centralAc.mp g.property) z
        (tsupport_mul_subset_right hq'), ?_⟩, by simp⟩
    rw [mem_preimage, height_mul_left]
    rfl
  refine ⟨⟨k, hk⟩, fun q => ?_⟩
  change S.indicator (1 : A → ℂ) (D.height q) * g.val.val q = _
  by_cases hp : D.height q ∈ S
  · rw [indicator_of_mem hp, indicator_of_mem ((he q).mp hp)]
    rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem (mt (he q).mpr hp)]

theorem compact_orbit (x : B) {u : H.orbital} (hu : u ∈ C.orbital h) :
    ∃ v ∈ C.compactOrbital h, ∀ b, v.val b =
      (centralSaturation H.chart C.lifts id {x}).indicator (1 : B → ℂ) b • u.val b := by
  obtain ⟨g, rfl⟩ := hu
  obtain ⟨k, hk⟩ := C.compact_cut h x g
  let f : C.tests D := ⟨k.val, centralCompact_le_centralAc D C.lifts C.ζ k.property⟩
  refine ⟨C.values h f, ⟨k, rfl⟩, fun b => ?_⟩
  let w : B → ℂ := (centralSaturation H.chart C.lifts id {x}).indicator 1
  let part (t : C.tests D) : Y.E.testSpace Y.S.χ :=
    ⟨_, (C.toKernel h t).property.2 b⟩
  have he : part f = w b • part g := by
    apply Subtype.ext
    funext q
    change HeightChart.point b (H.chart.height q) * k.val.val q =
      w b * (HeightChart.point b (H.chart.height q) * g.val.val q)
    rw [hk]
    by_cases hy : H.chart.height q = b
    · rw [hy, mul_left_comm]
    · simp [HeightChart.point, hy]
  change Y.tests.classOf (part f) = w b • Y.tests.classOf (part g)
  erw [he, map_smul Y.tests.classOf]

/-- Stable distributions restricted to the compact orbital classes
for the full lifted centre. -/
def projectCharacter (h : H.HeightComparison D) :
    stableGeom Y →ₗ[ℂ] Module.Dual ℂ (C.compactOrbital h) :=
  (C.compactOrbital h).subtype.dualMap.comp H.pairing

abbrev characterGeom (h : H.HeightComparison D) := LinearMap.range (C.projectCharacter h)

theorem pairing_zero {δ : stableGeom Y} (hd : C.projectCharacter h δ = 0) {u : H.orbital}
    (hu : u ∈ C.orbital h) : H.pairing δ u = 0 := by
  have step (S : Finset B) (v : H.orbital) (hv : v ∈ C.orbital h)
      (hs : ∀ b, b ∉ S → δ.val (v.val b) = 0) : H.pairing δ v = 0 := by
    induction S using Finset.induction_on generalizing v with
    | empty =>
      change (∑ᶠ b, δ.val (v.val b)) = 0
      simp_rw [fun b => hs b (Finset.notMem_empty b)]
      simp
    | @insert x S _ ih =>
      obtain ⟨w, hw, he⟩ := C.compact_orbit h x hv
      have hw' : H.pairing δ w = 0 := LinearMap.congr_fun hd ⟨w, hw⟩
      have he' : H.pairing δ (v - w) = 0 := by
        refine ih _ ((C.orbital h).sub_mem hv (C.compactOrbital_le h hw)) ?_
        intro b hb
        change δ.val (v.val b - w.val b) = 0
        rw [he, map_sub, map_smul]
        by_cases hbx : b = x
        · subst b
          have hx : x ∈ centralSaturation H.chart C.lifts id {x} := ⟨1, by simp⟩
          rw [indicator_of_mem hx, Pi.one_apply, one_smul, sub_self]
        · rw [hs b (by simp [hb, hbx]), smul_zero, sub_self]
      rwa [map_sub, hw', sub_zero] at he'
  have hs := H.finite_slices δ u
  exact step hs.toFinset u hu fun b hb => not_not.mp fun e => hb (hs.mem_toFinset.mpr e)

theorem ker_le : LinearMap.ker (C.projectCharacter h) ≤
    LinearMap.ker ((C.orbital h).subtype.dualMap.comp H.pairing) :=
  fun _ hd => LinearMap.ext fun u => C.pairing_zero h hd u.property

/-- Extension to the almost compact orbital classes of full character. -/
def extendCharacter (h : H.HeightComparison D) :
    C.characterGeom h →ₗ[ℂ] Module.Dual ℂ (C.orbital h) :=
  ((LinearMap.ker (C.projectCharacter h)).liftQ
    ((C.orbital h).subtype.dualMap.comp H.pairing) (C.ker_le h)).comp
      (C.projectCharacter h).quotKerEquivRange.symm.toLinearMap

theorem extendCharacter_project (δ : stableGeom Y) (u : C.orbital h) :
    C.extendCharacter h ((C.projectCharacter h).rangeRestrict δ) u = H.pairing δ u.val := by
  let q := C.projectCharacter h
  change (LinearMap.ker q).liftQ ((C.orbital h).subtype.dualMap.comp H.pairing) (C.ker_le h)
    (q.quotKerEquivRange.symm ⟨q δ, _⟩) u = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem extendCharacter_compact (d : C.characterGeom h) (k : C.compactOrbital h) :
    C.extendCharacter h d (Submodule.inclusion (C.compactOrbital_le h) k) = d.val k := by
  obtain ⟨δ, rfl⟩ := LinearMap.range_eq_top.mp (C.projectCharacter h).range_rangeRestrict d
  rw [C.extendCharacter_project]
  rfl

theorem character_ext [CharZero F] {u v : C.orbital h}
    (he : ∀ d : C.characterGeom h, C.extendCharacter h d u = C.extendCharacter h d v) :
    u = v := by
  refine Subtype.ext (H.pairing_ext fun δ => ?_)
  rw [← C.extendCharacter_project h δ u, ← C.extendCharacter_project h δ v, he]

end Langlands.Stabilization.Geometric.AuxiliaryHeight.FullCentre
