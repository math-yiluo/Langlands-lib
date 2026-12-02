import Langlands.Representation.Hecke.UnimodularStar
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Mathlib.MeasureTheory.Integral.Pi

/-! # Compact-open Hecke corners on a finite product -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.HarmonicAnalysis

namespace Langlands.Hecke

open HeckeAlgebra (normalizedIndicator normalizedIndicator_apply)

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {ι : Type u} [Fintype ι] {G : ι → Type v} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

section OpenSubgroup

variable (U : ∀ i, OpenSubgroup (G i))

/-- The open subgroup formed by taking the product of the chosen open subgroups. It is
compact when every factor is compact, by `isCompact_piOpenSubgroup`. -/
def piOpenSubgroup : OpenSubgroup (∀ i, G i) where
  toSubgroup := Subgroup.pi Set.univ (fun i => (U i).toSubgroup)
  isOpen' := by
    change IsOpen ((Subgroup.pi Set.univ (fun i => (U i).toSubgroup)) : Set (∀ i, G i))
    rw [Subgroup.coe_pi]
    exact isOpen_set_pi Set.finite_univ fun i _ => (U i).isOpen

theorem mem_piOpenSubgroup (x : ∀ i, G i) : x ∈ piOpenSubgroup U ↔ ∀ i, x i ∈ U i := by
  change x ∈ Subgroup.pi Set.univ (fun i => (U i).toSubgroup) ↔ _
  simp [Subgroup.mem_pi]

theorem isCompact_piOpenSubgroup (hU : ∀ i, IsCompact (U i : Set (G i))) :
    IsCompact (piOpenSubgroup U : Set (∀ i, G i)) :=
  isCompact_univ_pi hU

end OpenSubgroup

variable [∀ i, IsTopologicalGroup (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, SigmaFinite (μ i)]
  (U : ∀ i, OpenSubgroup (G i)) (hU : ∀ i, IsCompact (U i : Set (G i)))

local notation "ν" => Measure.pi μ
local notation "K" => piOpenSubgroup U
local notation "hK" => (isCompact_piOpenSubgroup U hU)
local notation "C" => HeckeAlgebra.Corner ν K hK
local notation "Ci[" i "]" => HeckeAlgebra.Corner (μ i) (U i) (hU i)

/-- A product of local Hecke functions is bi-invariant by the product subgroup. -/
def cornerPiTensor (a : ∀ i, Ci[i]) : C := by
  refine ⟨SchwartzBruhat.piTensor fun i => (a i).val, ?_⟩
  constructor
  · intro k x
    have hk := (mem_piOpenSubgroup U k.val).mp k.2
    change (∏ i, a i (k.val i * x i)) = ∏ i, a i (x i)
    exact Finset.prod_congr rfl fun i _ =>
      HeckeAlgebra.Corner.leftInvariant (μ i) (U i) (hU i) (a i) ⟨k.val i, hk i⟩ (x i)
  · intro k x
    have hk := (mem_piOpenSubgroup U k.val).mp k.2
    change (∏ i, a i (x i * k.val i)) = ∏ i, a i (x i)
    exact Finset.prod_congr rfl fun i _ =>
      HeckeAlgebra.Corner.rightInvariant (μ i) (U i) (hU i) (a i) ⟨k.val i, hk i⟩ (x i)

@[simp]
theorem cornerPiTensor_apply (a : ∀ i, Ci[i]) (x : ∀ i, G i) :
    cornerPiTensor μ U hU a x = ∏ i, a i (x i) := rfl

omit [∀ i, SecondCountableTopology (G i)]
  [∀ i, BorelSpace (G i)] [∀ i, (μ i).IsHaarMeasure] in
private theorem piTensor_hecke_mul (f g : ∀ i, HeckeAlgebra (μ i)) :
    (show HeckeAlgebra ν from SchwartzBruhat.piTensor f) *
      (show HeckeAlgebra ν from SchwartzBruhat.piTensor g) =
    (show HeckeAlgebra ν from SchwartzBruhat.piTensor fun i => f i * g i) := by
  ext x
  simp only [HeckeAlgebra.mul_apply, SchwartzBruhat.piTensor_apply]
  change (∫ y : (∀ i, G i), (∏ i, f i (y i)) * ∏ i, g i ((y i)⁻¹ * x i) ∂ν) =
    ∏ i, ∫ y, f i y * g i (y⁻¹ * x i) ∂(μ i)
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod fun i y => f i y * g i (y⁻¹ * x i)

theorem cornerPiTensor_mul (f g : ∀ i, Ci[i]) :
    cornerPiTensor μ U hU (fun i => f i * g i) =
      cornerPiTensor μ U hU f * cornerPiTensor μ U hU g :=
  Subtype.ext ((piTensor_hecke_mul μ (fun i => (f i).val) (fun i => (g i).val)).symm)

theorem cornerPiTensor_star (f : ∀ i, Ci[i]) :
    cornerPiTensor μ U hU (fun i => star (f i)) = star (cornerPiTensor μ U hU f) := by
  apply HeckeAlgebra.Corner.toHeckeAlgebra_injective ν K hK
  apply HeckeAlgebra.ext
  intro x
  simp only [cornerPiTensor_apply, HeckeAlgebra.Corner.star_apply]
  rw [map_prod]
  rfl

variable (hμ : ∀ i, μ i (U i : Set (G i)) = 1)

omit [∀ i, IsTopologicalGroup (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, BorelSpace (G i)] [∀ i, (μ i).IsHaarMeasure] in
include hμ in
private theorem piOpenSubgroup_measure : ν (K : Set (∀ i, G i)) = 1 := by
  change Measure.pi μ (Set.pi Set.univ (fun i => (U i : Set (G i)))) = 1
  rw [Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => hμ i

include hμ in
theorem cornerPiTensor_one : cornerPiTensor μ U hU (fun _ => 1) = 1 := by
  apply HeckeAlgebra.Corner.toHeckeAlgebra_injective ν K hK
  apply HeckeAlgebra.ext
  intro x
  rw [cornerPiTensor_apply]
  have h₁ (i : ι) (y : G i) :
      (1 : Ci[i]) y = (U i : Set (G i)).indicator (fun _ => (1 : ℂ)) y := by
    change normalizedIndicator (μ i) (U i) (hU i) y = _
    simp [normalizedIndicator_apply, measureReal_def, hμ i]
  change (∏ i, (1 : Ci[i]) (x i)) = normalizedIndicator ν K hK x
  simp only [h₁, normalizedIndicator_apply, measureReal_def, piOpenSubgroup_measure μ U hμ,
    ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul]
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem ((mem_piOpenSubgroup U x).mp hx i) _
  · obtain ⟨i, hi⟩ := not_forall.mp (fun h => hx ((mem_piOpenSubgroup U x).mpr h))
    rw [Set.indicator_of_notMem hx]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

section Coordinates

variable [DecidableEq ι]

private theorem cornerPiTensor_update_apply (i : ι) (f : Ci[i]) (x : ∀ i, G i) :
    cornerPiTensor μ U hU (Function.update (fun _ => 1) i f) x =
      f (x i) * ∏ j ∈ Finset.univ.erase i, (1 : Ci[j]) (x j) := by
  rw [cornerPiTensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

include hμ in
/-- Insert a single spherical Hecke function, using the units at the other coordinates. -/
def cornerPiCoordinate (i : ι) : Ci[i] →ₐ[ℂ] C := by
  let L : Ci[i] →ₗ[ℂ] C :=
    { toFun := fun f => cornerPiTensor μ U hU (Function.update (fun _ => 1) i f)
      map_add' := by
        intro f g
        apply HeckeAlgebra.Corner.toHeckeAlgebra_injective ν K hK
        apply HeckeAlgebra.ext
        intro x
        change cornerPiTensor μ U hU (Function.update (fun _ => 1) i (f + g)) x =
          cornerPiTensor μ U hU (Function.update (fun _ => 1) i f) x +
            cornerPiTensor μ U hU (Function.update (fun _ => 1) i g) x
        simp only [cornerPiTensor_update_apply]
        exact add_mul _ _ _
      map_smul' := by
        intro z f
        apply HeckeAlgebra.Corner.toHeckeAlgebra_injective ν K hK
        apply HeckeAlgebra.ext
        intro x
        change cornerPiTensor μ U hU (Function.update (fun _ => 1) i (z • f)) x =
          z * cornerPiTensor μ U hU (Function.update (fun _ => 1) i f) x
        simp only [cornerPiTensor_update_apply]
        exact mul_assoc _ _ _ }
  refine AlgHom.ofLinearMap L ?_ ?_
  · change cornerPiTensor μ U hU (Function.update (fun _ => 1) i 1) = 1
    rw [Function.update_eq_self, cornerPiTensor_one μ U hU hμ]
  · intro f g
    change cornerPiTensor μ U hU (Function.update (fun _ => 1) i (f * g)) =
      cornerPiTensor μ U hU (Function.update (fun _ => 1) i f) *
        cornerPiTensor μ U hU (Function.update (fun _ => 1) i g)
    rw [← cornerPiTensor_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp only [Function.update_self]
    · simp [Function.update_of_ne h]

@[simp]
theorem cornerPiCoordinate_apply (i : ι) (f : Ci[i]) :
    cornerPiCoordinate μ U hU hμ i f =
      cornerPiTensor μ U hU (Function.update (fun _ => 1) i f) := rfl

theorem cornerPiCoordinate_star (i : ι) (f : Ci[i]) :
    cornerPiCoordinate μ U hU hμ i (star f) = star (cornerPiCoordinate μ U hU hμ i f) := by
  simp only [cornerPiCoordinate_apply, ← cornerPiTensor_star]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]
    exact Subtype.ext (HeckeAlgebra.star_normalizedIndicator (μ j) (U j) (hU j)).symm

/-- A character evaluates a product test as the product of its coordinate evaluations. -/
theorem algHom_cornerPiTensor (χ : C →ₐ[ℂ] ℂ) (f : ∀ i, Ci[i]) :
    χ (cornerPiTensor μ U hU f) = ∏ i, χ (cornerPiCoordinate μ U hU hμ i (f i)) := by
  have h (s : Finset ι) :
      χ (cornerPiTensor μ U hU (fun i => if i ∈ s then f i else 1)) =
        ∏ i ∈ s, χ (cornerPiCoordinate μ U hU hμ i (f i)) := by
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.notMem_empty, ite_false, Finset.prod_empty, cornerPiTensor_one μ U hU hμ]
          using map_one χ
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have he : (fun j => if j ∈ insert i s then f j else 1) =
            fun j => Function.update (fun k => (1 : Ci[k])) i (f i) j *
              (if j ∈ s then f j else 1) := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [hi]
          · simp [hji]
        rw [he, cornerPiTensor_mul, map_mul, ih, cornerPiCoordinate_apply]
  simpa only [Finset.mem_univ, ite_true] using h Finset.univ

/-- Inserting a spherical function at one coordinate does not change its `L¹` norm. -/
theorem integral_norm_cornerPiCoordinate (i : ι) (f : Ci[i]) :
    (∫ x, ‖cornerPiCoordinate μ U hU hμ i f x‖ ∂ν) = ∫ x, ‖f x‖ ∂(μ i) := by
  have h₁ (j : ι) (x : G j) :
      ‖(1 : Ci[j]) x‖ = (U j : Set (G j)).indicator (fun _ => (1 : ℝ)) x := by
    change ‖normalizedIndicator (μ j) (U j) (hU j) x‖ = _
    by_cases hx : x ∈ U j <;> simp [normalizedIndicator_apply, measureReal_def, hμ j, hx]
  have hu (j : ι) : (∫ x, ‖(1 : Ci[j]) x‖ ∂(μ j)) = 1 := by
    simp_rw [h₁]
    rw [integral_indicator (U j).isOpen.measurableSet]
    simp [measureReal_def, hμ j]
  let g (j : ι) (x : G j) : ℝ := ‖Function.update (fun k => (1 : Ci[k])) i f j x‖
  calc
    _ = ∫ x : (∀ j, G j), ∏ j, g j (x j) ∂ν := by
      simp only [cornerPiCoordinate_apply, cornerPiTensor_apply, norm_prod, g]
    _ = ∏ j, ∫ x, g j x ∂(μ j) := integral_fintype_prod_eq_prod g
    _ = _ := by
      rw [Finset.prod_eq_single i]
      · simp only [g, Function.update_self]
      · intro j _ hj
        simpa only [g, Function.update_of_ne hj] using hu j
      · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

end Coordinates

include hμ in
private theorem project_piTensor (f : ∀ i, SchwartzBruhat (G i)) :
    HeckeAlgebra.Corner.project ν K hK (SchwartzBruhat.piTensor f) =
      cornerPiTensor μ U hU (fun i => HeckeAlgebra.Corner.project (μ i) (U i) (hU i) (f i)) := by
  apply (HeckeAlgebra.Corner.toHeckeAlgebra_injective ν K hK)
  rw [HeckeAlgebra.Corner.toHeckeAlgebra_project]
  have h₁ : normalizedIndicator ν K hK =
      (show HeckeAlgebra ν from SchwartzBruhat.piTensor fun i => normalizedIndicator (μ i) (U i) (hU i)) :=
    congrArg (HeckeAlgebra.Corner.toHeckeAlgebra ν K hK) (cornerPiTensor_one μ U hU hμ).symm
  rw [h₁, piTensor_hecke_mul, piTensor_hecke_mul]
  rfl

omit [∀ i, IsTopologicalGroup (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, Group (G i)] in
/-- A linear functional on the test functions of a finite product of Hausdorff spaces
that is nonzero on some test function is nonzero on some pure tensor, because the pure
tensors span. -/
private theorem exists_piTensor_ne_zero [∀ i, T2Space (G i)]
    (D : SchwartzBruhat (∀ i, G i) →ₗ[ℂ] ℂ) (f : SchwartzBruhat (∀ i, G i)) (h : D f ≠ 0) :
    ∃ a : ∀ i, SchwartzBruhat (G i), D (SchwartzBruhat.piTensor a) ≠ 0 := by
  by_contra hno
  have hzero (a : ∀ i, SchwartzBruhat (G i)) : D (SchwartzBruhat.piTensor a) = 0 :=
    by_contra fun ha => hno ⟨a, ha⟩
  have hle : Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := G))) ≤ LinearMap.ker D :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hzero a)
  exact h (hle (by rw [SchwartzBruhat.span_piTensor]; trivial))

/-- Commutativity of each compact-open corner implies commutativity of the
corner of the product group. -/
def FiniteProductCornerCommutativeStatement [∀ i, T2Space (G i)] : Prop :=
  (∀ i, μ i (U i : Set (G i)) = 1) →
    (∀ i (f g : Ci[i]), f * g = g * f) → ∀ f g : C, f * g = g * f

theorem finiteProductCornerCommutative [∀ i, T2Space (G i)] :
    FiniteProductCornerCommutativeStatement μ U hU := by
  classical
  intro hμ hcomm f g
  let P := HeckeAlgebra.Corner.project ν K hK
  let inc := HeckeAlgebra.Corner.toHeckeAlgebra ν K hK
  let eval (x : ∀ i, G i) : C →ₗ[ℂ] ℂ :=
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L (x : ∀ i, G i) (b : C) : SchwartzBruhat (∀ i, G i) →ₗ[ℂ] ℂ :=
    (eval x).comp ((LinearMap.mulRight ℂ b - LinearMap.mulLeft ℂ b).comp
      (P.comp (HeckeAlgebra.toTestFunction ν).symm.toLinearMap))
  have hL (x : ∀ i, G i) (b : C) (a : SchwartzBruhat (∀ i, G i)) :
      L x b a = (P a * b) x - (b * P a) x := rfl
  apply HeckeAlgebra.Corner.toHeckeAlgebra_injective ν K hK
  apply HeckeAlgebra.ext
  intro x
  by_contra hfg
  have hf : L x g (inc f) ≠ 0 := by
    rw [hL, HeckeAlgebra.Corner.project_toHeckeAlgebra]
    exact sub_ne_zero.mpr hfg
  obtain ⟨a, ha⟩ := exists_piTensor_ne_zero (L x g) _ hf
  let a₀ := P (SchwartzBruhat.piTensor a)
  have hg : L x a₀ (inc g) ≠ 0 := by
    rw [hL, HeckeAlgebra.Corner.project_toHeckeAlgebra]
    rw [hL] at ha
    exact sub_ne_zero.mpr (sub_ne_zero.mp ha).symm
  obtain ⟨b, hb⟩ := exists_piTensor_ne_zero (L x a₀) _ hg
  apply hb
  rw [hL, project_piTensor μ U hU hμ]
  dsimp only [a₀, P]
  rw [project_piTensor μ U hU hμ, ← cornerPiTensor_mul, ← cornerPiTensor_mul]
  simp only [hcomm, sub_self]

end Langlands.Hecke
