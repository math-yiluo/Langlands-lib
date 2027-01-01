import Langlands.Stabilization.Geometric.LocalAuxiliaryHeight
import Langlands.Stabilization.Geometric.LocalAuxiliaryValuation
import Langlands.Stabilization.Geometric.LocalCentralEpsilon
import Langlands.Endoscopy.GeometricTransfer.CentralTranslation

/-! # Full height and central data on the auxiliary extension -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.AuxiliaryHeight

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local HarishChandraSchwartz AlgebraicGeometry.PointTopology TraceFormula.Ordinary
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Y : StableSpace F}
  {B A : Type} [AddCommGroup B] [AddCommGroup A]
  (H : AuxiliaryHeight Y B) (D : HeightChart (rationalPoints Y.J) A)

/-- The projected height distinguishes full heights modulo the auxiliary kernel.
The kernel itself has compact full height fibres. -/
structure FullHeight : Prop where
  same : ∀ p q, H.chart.height p = H.chart.height q ↔
    ∃ c, D.height (Y.E.includeCenter c * p) = D.height q
  compact : ∀ a : A, IsCompact ((Y.E.project.ker : Set (rationalPoints Y.J)) ∩
    (fun g => D.linear (Additive.ofMul g)) ⁻¹' {a})

/-- Finite comparison of the full chart with the chart of stable slices. -/
abbrev HeightComparison : Prop := FiniteComparison Y D H.chart

/-- Exact equality modulo kernel periods suffices for the finite comparison. -/
theorem HeightComparison.of_exact
    (same : ∀ p q, H.chart.height p = H.chart.height q ↔
      ∃ c, D.height (Y.E.includeCenter c * p) = D.height q)
    (compact : ∀ a : A, IsCompact ((Y.E.project.ker : Set (rationalPoints Y.J)) ∩
      (fun g => D.linear (Additive.ofMul g)) ⁻¹' {a})) : H.HeightComparison D where
  descends p q e := (same p q).mpr ⟨1, by rw [map_one, one_mul, e]⟩
  cover := by
    intro b
    by_cases hb : ∃ q, H.chart.height q = b
    · obtain ⟨q, rfl⟩ := hb
      exact ⟨{D.height q}, finite_singleton _, fun p hp => (same p q).mp hp⟩
    · exact ⟨∅, finite_empty, fun p hp => (hb ⟨p, hp⟩).elim⟩
  compact := compact

theorem FullHeight.toComparison {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) A}
    (h : H.FullHeight D) : H.HeightComparison D :=
  HeightComparison.of_exact H D h.same h.compact

/-- A finite set of full heights can be chosen inside the projected fibre. -/
theorem HeightComparison.saturation {H : AuxiliaryHeight Y B} {D : HeightChart (rationalPoints Y.J) A}
    (h : H.HeightComparison D) (b : B) :
    ∃ s : Set A, s.Finite ∧ ∀ p, H.chart.height p = b ↔
      ∃ c, D.height (Y.E.includeCenter c * p) ∈ s := by
  obtain ⟨s, hs, hc⟩ := h.cover b
  refine ⟨s ∩ D.height '' (H.chart.height ⁻¹' {b}), hs.inter_of_left _, fun p => ⟨?_, ?_⟩⟩
  · intro hp
    obtain ⟨c, he⟩ := hc p hp
    exact ⟨c, he, _, (H.height_central c p).trans hp, rfl⟩
  · rintro ⟨c, _, q, hq, he⟩
    exact (H.height_central c p).symm.trans ((h.descends _ _ he.symm).trans hq)

/-- Compactness after projection implies compact support modulo the kernel. -/
theorem kernel_support (f : Y.E.testSpace Y.S.χ) : HasCompactSupportModulo Y.E.project.ker f.val := by
  classical
  choose L hL hmem using fun p : rationalPoints Y.J => exists_compact_mem_nhds p
  let U := fun p => Y.E.project '' interior (L p)
  have hU : ∀ p, IsOpen (U p) := fun p => Y.S.action.openMap _ isOpen_interior
  obtain ⟨K, hK, hs⟩ := f.property.2.2
  obtain ⟨s, h⟩ := hK.elim_finite_subcover U hU fun y _ => by
    obtain ⟨p, rfl⟩ := Y.S.action.surjective y
    exact mem_iUnion.mpr ⟨p, p, mem_interior_iff_mem_nhds.mpr (hmem p), rfl⟩
  refine ⟨⋃ p ∈ (s : Set (rationalPoints Y.J)), L p,
    s.finite_toSet.isCompact_biUnion (fun p _ => hL p), ?_⟩
  rw [tsupport, (show IsClosed (Function.support f.val) from
    (f.property.1.isClopen_fiber 0).compl.isClosed).closure_eq]
  intro x hx
  obtain ⟨p, hp, y, hy, he⟩ := mem_iUnion₂.mp (h (hs x hx))
  refine ⟨x / y, MonoidHom.mem_ker.mpr ?_, y,
    mem_iUnion₂.mpr ⟨p, hp, interior_subset hy⟩, div_mul_cancel x y⟩
  rw [map_div, he, div_self']

variable {H D} [TotallyDisconnectedSpace (rationalPoints Y.J)]

theorem HeightComparison.mem_ac (h : H.HeightComparison D) (f : H.tests) : f.val ∈ D.ac := by
  classical
  refine ⟨f.property.1, fun a => ?_⟩
  by_cases ha : ∃ p, D.height p = a
  · obtain ⟨p, rfl⟩ := ha
    let g : Y.E.testSpace Y.S.χ := ⟨_, f.property.2 (H.chart.height p)⟩
    have hg := mem_ac_of_hasCompactSupportModulo D h.compact
      (auxiliary_uniform (Y := Y) g) (kernel_support (Y := Y) g)
    have he : D.cut (HeightChart.point (D.height p)) f.val =
        D.cut (HeightChart.point (D.height p)) g.val := by
      funext q
      by_cases e : D.height q = D.height p
      · have eq := h.descends q p e
        simp [g, HeightChart.cut, HeightChart.point, eq]
      · simp [HeightChart.cut, HeightChart.point, e]
    rw [he]
    exact hg.2 _
  · have he : D.cut (HeightChart.point a) f.val = 0 := by
      funext q
      simp [HeightChart.cut, HeightChart.point, show D.height q ≠ a from fun e => ha ⟨q,e⟩]
    rw [he]
    exact Submodule.zero_mem _

theorem HeightComparison.mem_tests (h : H.HeightComparison D) (f : D.ac)
    (hc : ∀ c p, f.val (Y.E.includeCenter c * p) = ((Y.S.χ c)⁻¹ : ℂˣ).val * f.val p) :
    f.val ∈ H.tests := by
  classical
  refine ⟨f.property.1, fun b => ?_⟩
  have hl : IsLocallyConstant H.chart.height := H.chart.loc.comp (H.chart.origin + ·)
  obtain ⟨K, hk⟩ := f.property.1
  refine ⟨(hl.comp (HeightChart.point b)).mul (IsBiInvariant.isLocallyConstant hk), ?_, ?_⟩
  · intro c p
    simp only [HeightChart.cut, LinearMap.coe_mk, AddHom.coe_mk, H.height_central, hc]
    ring
  · obtain ⟨s, hs, cover⟩ := h.cover b
    choose K hK hsup using exists_isCompact_heightFibre D f
    have cont : Continuous Y.E.project := continuous_rationalPointMap F Y.E.π.hom.hom
    refine ⟨_, (hs.isCompact_biUnion (fun a _ => hK a)).image cont, fun p hp => ?_⟩
    have e : H.chart.height p = b := by
      by_contra hn
      exact hp (by simp [HeightChart.cut, HeightChart.point, hn])
    obtain ⟨c, he⟩ := cover p e
    have hker : Y.E.includeCenter c ∈ Y.E.project.ker := by
      rw [Y.S.action.kernel]
      exact ⟨c, rfl⟩
    refine ⟨_, mem_iUnion₂.mpr ⟨_, he, hsup _ _ rfl ?_⟩,
      by rw [map_mul, MonoidHom.mem_ker.mp hker, one_mul]⟩
    rw [hc]
    exact mul_ne_zero (Units.ne_zero _) fun hz => hp (by simp [HeightChart.cut, hz])

/-- Comparison of the two support conditions for tests with the kernel character. -/
theorem HeightComparison.mem_iff (h : H.HeightComparison D) (f : rationalPoints Y.J → ℂ) :
    f ∈ H.tests ↔ f ∈ D.ac ∧
      ∀ c p, f (Y.E.includeCenter c * p) = ((Y.S.χ c)⁻¹ : ℂˣ).val * f p :=
  ⟨fun hf => ⟨h.mem_ac ⟨f, hf⟩, H.central ⟨f, hf⟩⟩,
    fun hf => h.mem_tests ⟨f, hf.1⟩ hf.2⟩

theorem FullHeight.mem_ac (h : H.FullHeight D) (f : H.tests) : f.val ∈ D.ac :=
  h.toComparison.mem_ac f

theorem FullHeight.mem_tests (h : H.FullHeight D) (f : D.ac)
    (hc : ∀ c p, f.val (Y.E.includeCenter c * p) = ((Y.S.χ c)⁻¹ : ℂˣ).val * f.val p) :
    f.val ∈ H.tests :=
  h.toComparison.mem_tests f hc

theorem FullHeight.mem_iff (h : H.FullHeight D) (f : rationalPoints Y.J → ℂ) :
    f ∈ H.tests ↔ f ∈ D.ac ∧
      ∀ c p, f (Y.E.includeCenter c * p) = ((Y.S.χ c)⁻¹ : ℂˣ).val * f p :=
  h.toComparison.mem_iff f

variable (Y) in
/-- A character on the entire inverse image of the prescribed centre. -/
structure FullCentre where
  Z : Subgroup (rationalPoints Y.H)
  central : Z.comap Y.E.project ≤ centralPoints Y.J
  ζ : Z.comap Y.E.project →* Circle
  restrict : ∀ c (z : Z.comap Y.E.project), z.val = Y.E.includeCenter c →
    (ζ z : ℂ)⁻¹ = ((Y.S.χ c)⁻¹ : ℂˣ).val

namespace FullCentre

variable (C : FullCentre Y) (h : H.HeightComparison D)

abbrev lifts := C.Z.comap Y.E.project

abbrev tests (D : HeightChart (rationalPoints Y.J) A) := centralAc D C.lifts C.ζ

include h in
theorem compatible (f : C.tests D) : f.val.val ∈ H.tests := by
  apply h.mem_tests f.val
  intro c p
  have hk : Y.E.includeCenter c ∈ Y.E.project.ker := by
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  let z : C.lifts := ⟨Y.E.includeCenter c, by
    change Y.E.project (Y.E.includeCenter c) ∈ C.Z
    rw [MonoidHom.mem_ker.mp hk]
    exact C.Z.one_mem⟩
  exact (mem_centralAc.mp f.property z p).trans (congrArg (· * f.val.val p) (C.restrict c z rfl))

/-- The same test, viewed with the projected height and the kernel character. -/
def toKernel (h : H.HeightComparison D) : C.tests D →ₗ[ℂ] H.tests :=
  (D.ac.subtype.comp (centralAc D C.lifts C.ζ).subtype).codRestrict H.tests (C.compatible h)

/-- Stable orbital values of one almost compact test with full central character. -/
def values (h : H.HeightComparison D) : C.tests D →ₗ[ℂ] H.orbital :=
  H.slices.rangeRestrict.comp (C.toKernel h)

abbrev orbital (h : H.HeightComparison D) := LinearMap.range (C.values h)

def slice (h : H.HeightComparison D) (f : C.tests D) (p : Regular Y.φ) : Y.E.testSpace Y.S.χ :=
  ⟨_, (C.toKernel h f).property.2 (H.chart.height p.val)⟩

theorem eval_values (f : C.tests D) (p : Regular Y.φ) :
    H.eval p (C.values h f) = Y.tests.orbital p (C.slice h f p) := by
  change Y.tests.orbital p
    (⟨_, (C.toKernel h f).property.2 (H.height (H.parameter.index p))⟩ : Y.E.testSpace Y.S.χ) = _
  apply congrArg (Y.tests.orbital p)
  apply Subtype.ext
  change H.chart.cut (HeightChart.point (H.height (H.fibres.Q.value (Y.E.project p.val))))
    f.val.val = H.chart.cut (HeightChart.point (H.chart.height p.val)) f.val.val
  rw [H.factors]

def shift (z : C.lifts) : Regular Y.φ ↪ Regular Y.φ :=
  CentralTranslation.regular Y.φ ⟨z.val, C.central z.property⟩

theorem translate_slice (f : C.tests D) (z : C.lifts) (p : Regular Y.φ) :
    CentralTranslation.stable Y ⟨z.val, C.central z.property⟩ (C.slice h f (C.shift z p)) =
      (C.ζ z : ℂ)⁻¹ • C.slice h f p := by
  classical
  apply Subtype.ext
  funext x
  change HeightChart.point (H.chart.height (z.val * p.val)) (H.chart.height (z.val * x)) *
    f.val.val (z.val * x) = (C.ζ z : ℂ)⁻¹ *
      (HeightChart.point (H.chart.height p.val) (H.chart.height x) * f.val.val x)
  rw [height_mul_left, height_mul_left, mem_centralAc.mp f.property z x]
  simp only [HeightChart.point, add_left_inj]
  ring

theorem equivariant [CharZero F] (u : C.orbital h) (z : C.lifts) (p : Regular Y.φ) :
    H.eval (C.shift z p) u.val = (C.ζ z : ℂ)⁻¹ * H.eval p u.val := by
  obtain ⟨f, hf⟩ := u.property
  rw [← hf, C.eval_values h f, C.eval_values h f]
  refine (CentralTranslation.stable_orbital Y ⟨z.val, C.central z.property⟩ p _).trans ?_
  rw [C.translate_slice h f z p]
  exact map_smul (Y.tests.orbital p) (C.ζ z : ℂ)⁻¹ (C.slice h f p)

end FullCentre

end Langlands.Stabilization.Geometric.AuxiliaryHeight
