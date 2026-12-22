import Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete
import Langlands.Stabilization.Ordinary.Spectral.InfinitesimalSlice

/-! Projected adelic discrete traces restricted to sets of unitary classes. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete

open DiscreteCoverage DiscretePowers

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
  {D : DiscreteSystem.{w} G} {t : ℝ}

/-- Restriction before summing the ordinary discrete character expansion. -/
def selectedValue (D : DiscreteSystem.{w} G) (t : ℝ) (r : Set (DiscreteClass G))
    (x : Tests D) : ℂ :=
  ∑' π : {π : D.Support t // D.tag π ∈ r}, aDisc D (D.tag π.val) * character D (D.tag π.val) x

theorem selectedValue_extend (r : Set (DiscreteClass G)) (M : D.Level) (f : M.Tests)
    (hf : M.Estimated t f) : selectedValue D t r (extend M f) = selected M t r f :=
  (selected_expansion M t r f hf).tsum_eq

variable (L : D.Level) (he : ∀ M, Refines L M → ∀ f, M.Estimated t f)

/-- Linearity on projected tuples uses the trace estimates only on refinements
of one level, even when testing two different tuples. -/
def selectedForm (he : ∀ M, Refines L M → ∀ f, M.Estimated t f)
    (r : Set (DiscreteClass G)) : Tests D →ₗ[ℂ] ℂ where
  toFun := selectedValue D t r
  map_add' x y := by
    obtain ⟨M, h, ⟨f, rfl⟩, g, rfl⟩ := pair L x y
    rw [← map_add, selectedValue_extend r M _ (he M h _),
      selectedValue_extend r M f (he M h f), selectedValue_extend r M g (he M h g)]
    refine (selected_expansion M t r _ (he M h _)).unique ?_
    refine ((selected_expansion M t r f (he M h f)).add
      (selected_expansion M t r g (he M h g))).congr_fun fun π => ?_
    rw [M.value_add π.val (he M h f) (he M h g), mul_add]
  map_smul' a x := by
    obtain ⟨_, M, _, h, f, rfl⟩ := (eventually_range L x).exists
    change _ = a * _
    rw [← map_smul, selectedValue_extend r M _ (he M h _), selectedValue_extend r M f (he M h f)]
    refine (selected_expansion M t r _ (he M h _)).unique ?_
    refine ((selected_expansion M t r f (he M h f)).mul_left a).congr_fun fun π => ?_
    rw [M.value_smul π.val a (he M h f), mul_left_comm]

variable {Ω : Type*} (c : ∀ i, InfChar D i → Ω)

/-- Contribution of a common infinitesimal parameter, using the canonical
infinitesimal characters of the components. -/
def ordinarySlice (he : ∀ M, Refines L M → ∀ f, M.Estimated t f)
    (c : ∀ i, InfChar D i → Ω) (ω : Ω) : Tests D →ₗ[ℂ] ℂ :=
  selectedForm L he (fibre c ω)

theorem ordinarySlice_extend (ω : Ω) (M : D.Level) (f : M.Tests) (hf : M.Estimated t f) :
    ordinarySlice L he c ω (extend M f) = slice c M t f ω :=
  selectedValue_extend (fibre c ω) M f hf

theorem hasSum_ordinarySlice (x : Tests D) :
    HasSum (fun ω => ordinarySlice L he c ω x) (distribution L he x) := by
  obtain ⟨_, M, _, h, f, rfl⟩ := (eventually_range L x).exists
  exact (hasSum_slice c M t f (he M h f)).congr_fun fun ω =>
    ordinarySlice_extend L he c ω M f (he M h f)

/-- A slice with no supporting class at the given radius vanishes. -/
theorem ordinarySlice_eq_zero (ω : Ω) (h : ∀ π : D.Support t, label c π ≠ ω) :
    ordinarySlice L he c ω = 0 := by
  have : IsEmpty {π : D.Support t // D.tag π ∈ fibre c ω} :=
    ⟨fun π => h π.val ((mem_fibre c π.val ω).mp π.property)⟩
  apply LinearMap.ext
  intro x
  change selectedValue D t (fibre c ω) x = 0
  simp [selectedValue]

end Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete
