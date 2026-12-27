import Langlands.Stabilization.Ordinary.Spectral.CentralOrbitalProjection
import Langlands.Stabilization.Ordinary.Spectral.CentralCuspidality
import Langlands.Stabilization.Geometric.LocalShalikaGerm
import Langlands.Stabilization.Local.EpsilonGerm

/-! # A compact orbital section preserving local vanishing -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

open Filter MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Local.Epsilon Langlands.Stabilization.Geometric
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B} {ι : Type*} {O : OrbitalChart D ι}
  {Z : Subgroup G} [SMul Z ι] {ζ : Z →* Circle} {S : Set ι}
  (h : IsCentralTranslation O Z ζ) (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)
  {Q : Type*} {q : B → Q} {s : Q → B} (hq : IsHeightProjection D Z q)
  (hs : Function.RightInverse s q)

include hq hs in
theorem finite_centralSliceMap (x : (centralCompactTests O Z ζ S).Q) :
    Function.HasFiniteSupport (fun a => centralSliceMap O h hS (s a) x) := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨C, hC, hf⟩ := (mem_centralCompact.mp φ.property).2
  apply ((finite_height_image D hC).image q).subset
  intro a ha
  by_contra hn
  apply ha
  change O.compact.classOf (D.slice (s a) φ.val) = 0
  have hz : D.slice (s a) φ.val = 0 := by
    apply Subtype.ext
    funext g
    change point (s a) (D.height g) * φ.val.val g = 0
    by_cases hg : φ.val.val g = 0
    · rw [hg, mul_zero]
    have hh : D.height g ≠ s a := by
      intro he
      obtain ⟨z, hz, c, hcc, rfl⟩ := hf (subset_tsupport _ hg)
      apply hn
      refine ⟨D.height c, ⟨c, hcc, rfl⟩, Eq.trans ((hq _ (s a)).mpr ⟨⟨z, hz⟩, ?_⟩) (hs a)⟩
      rwa [height_mul_left] at he
    simp [point, hh]
  rw [hz, map_zero]

variable (H : OrbitalTranslation O Z) (ω : SmoothUnitaryCharacter Z)
  [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] (dz : Measure Z) [dz.IsHaarMeasure]
  (hZ : IsClosed (Z : Set G)) (hc : Z ≤ Subgroup.center G)
  (hD : ∀ b : B, IsCompact ((Z : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

/-- Lift a compact orbital class modulo the centre using a single height in
each coset, normalized by the volume of the central height kernel. -/
def centralOrbitalSection (hq : IsHeightProjection D Z q) (hs : Function.RightInverse s q) :
    (centralCompactTests O Z ω.toMonoidHom S).Q →ₗ[ℂ] O.compact.Q where
  toFun x := (dz.real (shiftFibre D Z 0 0) : ℂ)⁻¹ •
    ∑ᶠ a, centralSliceMap O (H.central ω.toMonoidHom) hS (s a) x
  map_add' x y := by
    simp_rw [map_add]
    rw [finsum_add_distrib (finite_centralSliceMap (H.central ω.toMonoidHom) hS hq hs x)
      (finite_centralSliceMap (H.central ω.toMonoidHom) hS hq hs y), smul_add]
  map_smul' c x := by
    simp_rw [map_smul]
    rw [← smul_finsum, smul_comm]
    rfl

include hD in
theorem centralOrbitalSection_rightInverse :
    Function.RightInverse (centralOrbitalSection hS H ω dz hq hs)
      (centralOrbitalProjection H S ω dz hZ hc hD) := by
  intro x
  apply (orbitalQuotient _).2
  intro i
  let c : ℂ := dz.real (shiftFibre D Z 0 0)
  have hne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (shiftFibre_mass_pos dz hD).ne'
  let F := (centralCompactTests O Z ω.toMonoidHom S).eval i |>.comp
    (centralOrbitalProjection H S ω dz hZ hc hD)
  let b := q (O.ht i.val)
  let u := fun a => centralSliceMap O (H.central ω.toMonoidHom) hS (s a) x
  have hu : Function.HasFiniteSupport u :=
    finite_centralSliceMap (H.central ω.toMonoidHom) hS hq hs x
  have hv (a : Q) : F (u a) = c • (point a b *
      (centralCompactTests O Z ω.toMonoidHom S).eval i x) := by
    have he : O.ht i.val ∈ centralSaturation D Z id {s a} ↔ b = a := by
      rw [hq.mem_saturation, hs a]
    dsimp only [F, u, centralSliceMap, LinearMap.comp_apply]
    rw [centralOrbitalProjection_component, map_smul, eval_centralComponent,
      eval_centralCompactToCentral O (H.central ω.toMonoidHom) hS x i]
    by_cases hy : O.ht i.val ∈ centralSaturation D Z id {s a}
    · rw [Set.indicator_of_mem hy]
      simp [point, he.mp hy, c]
    · rw [Set.indicator_of_notMem hy]
      simp [point, mt he.mpr hy]
  change F (c⁻¹ • ∑ᶠ a, u a) = _
  have hF := F.toAddMonoidHom.map_finsum hu
  change F (∑ᶠ a, u a) = ∑ᶠ a, F (u a) at hF
  rw [map_smul, hF]
  rw [finsum_eq_single _ b, hv]
  · rw [show point b b = 1 by simp [point], one_mul, inv_smul_smul₀ hne]
  · intro a ha
    rw [hv]
    simp [point, Ne.symm ha]

variable {Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R]
  {p : ι → Y} {a : S → R} {X : Set R} {E : Set Y}
  {r : ι → S} (hr : ∀ i, ∃ z : Z, z • (r i).val = i)
  (ht : ∀ c ∈ E, ∃ d ∈ X, Tendsto r (classFilter p c) (classFilter a d))

omit [Z.Normal] [MeasurableSpace Z] [BorelSpace Z] in
include hr ht in
theorem centralSliceMap_mem_tests00 (b : B) {x : (centralCompactTests O Z ζ S).Q}
    (hx : x ∈ tests00 (centralCompactTests O Z ζ S) a X) :
    centralSliceMap O h hS b x ∈ tests00 O.compact p E := by
  simp only [tests00, Submodule.mem_iInf, regularNear_singleton] at hx ⊢
  intro c hc
  obtain ⟨d, hd, htd⟩ := ht c hc
  have hv : ∀ᶠ j in classFilter a d, (centralCompactTests O Z ζ S).eval j x = 0 := hx d hd
  change ∀ᶠ i in classFilter p c, O.compact.eval i (centralSliceMap O h hS b x) = 0
  filter_upwards [htd.eventually hv] with i hi
  obtain ⟨z, hz⟩ := hr i
  rw [← hz, eval_centralSliceMap, hi, mul_zero, mul_zero]

omit [Z.Normal] [BorelSpace Z] [dz.IsHaarMeasure] in
include hr ht in
theorem centralOrbitalSection_mem_tests00 {x : (centralCompactTests O Z ω.toMonoidHom S).Q}
    (hx : x ∈ tests00 (centralCompactTests O Z ω.toMonoidHom S) a X) :
    centralOrbitalSection hS H ω dz hq hs x ∈ tests00 O.compact p E := by
  classical
  let u := fun t => centralSliceMap O (H.central ω.toMonoidHom) hS (s t) x
  have hu : (Function.support u).Finite :=
    finite_centralSliceMap (H.central ω.toMonoidHom) hS hq hs x
  change (dz.real (shiftFibre D Z 0 0) : ℂ)⁻¹ • (∑ᶠ t, u t) ∈ _
  apply Submodule.smul_mem
  rw [finsum_eq_sum_of_support_subset u (show Function.support u ⊆ hu.toFinset by simp)]
  exact Submodule.sum_mem _ fun t _ =>
    centralSliceMap_mem_tests00 (H.central ω.toMonoidHom) hS hr ht (s t) hx

/-- The lift on the subspace defined by vanishing at exceptional parameters. -/
def centralOrbitalSection00 (hr : ∀ i, ∃ z : Z, z • (r i).val = i)
    (ht : ∀ c ∈ E, ∃ d ∈ X, Tendsto r (classFilter p c) (classFilter a d)) :
    tests00 (centralCompactTests O Z ω.toMonoidHom S) a X →ₗ[ℂ] tests00 O.compact p E :=
  (centralOrbitalSection hS H ω dz hq hs).restrict
    (fun _ hx => centralOrbitalSection_mem_tests00 hS hq hs H ω dz hr ht hx)

theorem centralOrbitalProjection_section00
    (x : tests00 (centralCompactTests O Z ω.toMonoidHom S) a X) :
    centralOrbitalProjection H S ω dz hZ hc hD
      (centralOrbitalSection00 hS hq hs H ω dz hr ht x).val = x.val :=
  centralOrbitalSection_rightInverse hS hq hs H ω dz hZ hc hD x.val

end Langlands.Stabilization.Ordinary.Spectral
