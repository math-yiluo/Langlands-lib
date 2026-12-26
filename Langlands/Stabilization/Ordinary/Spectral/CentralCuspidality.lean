import Langlands.Stabilization.Ordinary.Spectral.CentralSlices

/-! # Cuspidality of compact slices of an equivariant class -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 900000

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {B : Type*} [AddCommGroup B] {D : HeightChart G B}
  {ι Y R : Type*} [TopologicalSpace Y] [TopologicalSpace R]
  (O : OrbitalChart D ι) {Z : Subgroup G} {ζ : Z →* Circle} {S : Set ι}
  {p : ι → Y} {a : S → R}

theorem centralComponent_vanish {k : R → B} (hl : IsLocallyConstant k)
    (hh : ∀ j : S, O.ht j = k (a j))
    {J : ∀ d : R, Set (geometricAt (centralCompactTests O Z ζ S) (classFilter a d))}
    {x : (centralTests O Z ζ).Q} (hx : IsCentralCuspidalOn O S k J x)
    (y : B) (d : R) {τ : geometricAt (centralCompactTests O Z ζ S) (classFilter a d)}
    (hτ : τ ∈ Submodule.span ℂ (J d)) : τ.val (centralComponent O S y x) = 0 := by
  have hz : τ.val (centralComponent O S (k d) x) = 0 := by
    induction hτ using Submodule.span_induction with
    | mem σ hσ => exact hx d σ hσ
    | zero => rfl
    | add σ ρ _ _ hs hr =>
      change σ.val _ + ρ.val _ = 0
      rw [hs, hr, zero_add]
    | smul c σ _ hs =>
      change c • σ.val _ = 0
      rw [hs, smul_zero]
  let b := (centralSaturation D Z id {y}).indicator (1 : B → ℂ) (k d)
  have hv : centralComponent O S y x - b • centralComponent O S (k d) x ∈
      vanishing (centralCompactTests O Z ζ S) (classFilter a d) := by
    have he : ∀ᶠ j in classFilter a d, k (a j) = k d := (hl.eventually_eq d).comap a
    change ∀ᶠ j in classFilter a d, (centralCompactTests O Z ζ S).eval j _ = 0
    filter_upwards [he, eventually_eval_centralComponent O S hl hh x d] with j hj h
    rw [map_sub, map_smul, h, eval_centralComponent, hh, hj, smul_eq_mul, sub_self]
  have he := (Submodule.mem_dualAnnihilator _).mp τ.property _ hv
  rwa [map_sub, map_smul, hz, smul_zero, sub_zero] at he

variable [SMul Z ι] (hZ : IsCentralTranslation O Z ζ)
  (hS : ∀ i, ∃ (z : Z) (j : ι), j ∈ S ∧ z • j = i)

/-- Extract a single ordinary compact slice from a compact-modulo-centre orbital class. -/
def centralSliceMap (y : B) : (centralCompactTests O Z ζ S).Q →ₗ[ℂ] O.compact.Q :=
  (O.component y).comp ((centralToAlmost O Z ζ).comp (centralCompactToCentral O hZ hS))

theorem centralSliceMap_component (y : B) (x : (centralTests O Z ζ).Q) :
    centralSliceMap O hZ hS y (centralComponent O S y x) =
      O.component y (centralToAlmost O Z ζ x) := by
  obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ x
  have hm : y ∈ centralSaturation D Z id {y} := ⟨1, by simp⟩
  change O.compact.kernel.mkQ
    (D.slice y (acCut D ((centralSaturation D Z id {y}).indicator 1) φ.val)) =
      O.compact.kernel.mkQ (D.slice y φ.val)
  rw [slice_acCut, Set.indicator_of_mem hm, Pi.one_apply, one_smul]

theorem eval_centralSliceMap (y : B) (u : (centralCompactTests O Z ζ S).Q)
    (z : Z) (j : S) : O.compact.eval (z • j.val) (centralSliceMap O hZ hS y u) =
      HeightChart.point y (O.ht (z • j.val)) * ((ζ z : ℂ)⁻¹ *
        (centralCompactTests O Z ζ S).eval j u) := by
  rw [centralSliceMap, LinearMap.comp_apply, LinearMap.comp_apply, eval_component,
    eval_centralToAlmost, eval_smul hZ, eval_centralCompactToCentral O hZ hS u j]

variable {r : ι → S} (hr : ∀ i, ∃ z : Z, z • (r i).val = i)

/-- Restriction to the central test space at height `y`, supported at the image class
when the choice of representatives preserves the indicated class filters. -/
def centralGerm (y : B) {c : Y} {d : R} (ht : Tendsto r (classFilter p c) (classFilter a d))
    (τ : geometricAt O.compact (classFilter p c)) :
    geometricAt (centralCompactTests O Z ζ S) (classFilter a d) := by
  refine ⟨τ.val.comp (centralSliceMap O hZ hS y), (Submodule.mem_dualAnnihilator _).mpr ?_⟩
  intro u hu
  apply (Submodule.mem_dualAnnihilator _).mp τ.property
  change ∀ᶠ j in classFilter a d, (centralCompactTests O Z ζ S).eval j u = 0 at hu
  change ∀ᶠ i in classFilter p c, O.compact.eval i (centralSliceMap O hZ hS y u) = 0
  filter_upwards [ht.eventually hu] with i hi
  obtain ⟨z, hz⟩ := hr i
  rw [← hz, eval_centralSliceMap, hi, mul_zero, mul_zero]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem tendsto_class_representatives {ψ : Y → R} (hψ : Continuous ψ)
    (he : ∀ i, a (r i) = ψ (p i)) (c : Y) : Tendsto r (classFilter p c) (classFilter a (ψ c)) := by
  rw [classFilter, classFilter, tendsto_comap_iff]
  have h : a ∘ r = ψ ∘ p := funext he
  rw [h]
  exact (hψ.tendsto c).comp tendsto_comap

theorem isCuspidalOn_of_central {h : Y → B} {k : R → B}
    (hl : IsLocallyConstant k) (hh : ∀ j : S, O.ht j = k (a j))
    {x : (centralTests O Z ζ).Q}
    {J : ∀ d : R, Set (geometricAt (centralCompactTests O Z ζ S) (classFilter a d))}
    (hx : IsCentralCuspidalOn O S k J x)
    {Ind : ∀ c : Y, Set (geometricAt O.compact (classFilter p c))}
    {ψ : Y → R} (ht : ∀ c, Tendsto r (classFilter p c) (classFilter a (ψ c)))
    (hi : ∀ c, ∀ τ ∈ Ind c,
      centralGerm O hZ hS hr (h c) (ht c) τ ∈ Submodule.span ℂ (J (ψ c))) :
    IsCuspidalOn O h Ind (centralToAlmost O Z ζ x) := by
  intro c τ hτ
  rw [← centralSliceMap_component O hZ hS]
  exact centralComponent_vanish O hl hh hx (h c) (ψ c) (hi c τ hτ)

end Langlands.Stabilization.Ordinary.Spectral
