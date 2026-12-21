import Langlands.Stabilization.Geometric.CentralTraceMultiplier
import Langlands.Representation.RealReductive.HarishChandraTraceCompression
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Separating central translates by trace multipliers -/

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive
open scoped Manifold ContDiff

universe u v w t

namespace Langlands.Stabilization.Geometric

/-- Cyclicity absorbs a two-sided translation into the coefficient of the trace. -/
private theorem trace_translate {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (r : G →* Module.End ℂ V) (B : Module.End ℂ V) (a g b : G) :
    LinearMap.trace ℂ V (B * r (a * g * b)) =
      LinearMap.trace ℂ V (r b * B * r a * r g) := by
  rw [map_mul r, map_mul r, ← mul_assoc, LinearMap.trace_mul_comm ℂ _ (r b)]
  simp only [mul_assoc]

/-- A power of the difference of the two central operators gives a separating
class function whose pullback preserves the bi-`K`-finite test space. -/
theorem centralTraceMultiplier
    (H : Type u) [Group H] (V : Type v) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : H →* Module.End ℂ V)
    (z y : H) (hz : z ∈ Subgroup.center H) (hy : y ∈ Subgroup.center H)
    (hsz : (ρ z).IsSemisimple) (hsy : (ρ y).IsSemisimple) (hne : ρ z ≠ ρ y)
    (𝔸 : Type w) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type t) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (ι : G →* H)
    (hsmooth :
      letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ∀ B : Module.End ℂ V, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun g => LinearMap.trace ℂ V (B * ρ (ι g)))) :
    CentralTraceMultiplierStatement H V ρ z y hz hy hsz hsy hne 𝔸 G R ι hsmooth := by
  have hcenter (c : H) (hc : c ∈ Subgroup.center H) (x : H) : Commute (ρ c) (ρ x) := by
    show ρ c * ρ x = ρ x * ρ c
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hc x]
  let D := ρ z - ρ y
  have hD : D.IsSemisimple := Module.End.IsSemisimple.sub_of_commute (hcenter z hz y) hsz hsy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, LinearMap.trace ℂ V (D ^ (n + 1)) ≠ 0 := by
    by_contra! h
    exact sub_ne_zero.mpr hne (Module.End.eq_zero_of_isNilpotent_isSemisimple
      (isNilpotent_of_complex_power_traces h) hD)
  have hcomm (x : H) : Commute (D ^ n) (ρ x) :=
    ((hcenter z hz x).sub_left (hcenter y hy x)).pow_left n
  refine ⟨n, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_succ, show D = ρ z - ρ y from rfl, mul_sub, map_sub] at hn
    exact sub_ne_zero.mp hn
  · intro h x
    rw [trace_translate, ← (hcomm x).eq, mul_assoc (D ^ n) (ρ x), ← map_mul ρ, mul_inv_cancel,
      map_one, mul_one]
  · intro c hc u hu
    have hcu := (hcomm u).mul_left (hcenter c hc u)
    have hnilt := (hcu.sub_right (Commute.one_right _)).isNilpotent_mul_left hu
    have ht := isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hnilt)
    rw [mul_sub, mul_one, map_sub] at ht
    rw [map_mul ρ, ← mul_assoc]
    exact sub_eq_zero.mp ht
  · intro f hf
    obtain ⟨hf, W, hW, hfW⟩ := hf
    obtain ⟨hfs, hfc⟩ := R.mem_smoothTestFunctions.mp hf
    let r := ρ.comp ι
    let C : Module.End ℂ V →ₗ[ℂ] (G → ℂ) :=
      LinearMap.pi fun g => (LinearMap.trace ℂ V).comp (LinearMap.mulRight ℂ (r g))
    refine ⟨⟨?_, C.range * W, (Submodule.fg_range C).mul hW, ?_⟩, tsupport_mul_subset_right⟩
    · let := moduleNormedRing 𝔸
      let := moduleNormedAlgebra 𝔸
      let := R.expChartedSpace
      let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact (contDiff_fst.mul contDiff_snd).contMDiff⟩
      exact R.mem_smoothTestFunctions.mpr ⟨(hsmooth (D ^ n)).mul hfs, hfc.mul_left⟩
    · intro p
      have hm : (fun g => LinearMap.trace ℂ V (D ^ n * r ((p.1 : G) * g * (p.2 : G)))) ∈
          C.range := by
        refine ⟨r p.2 * D ^ n * r p.1, ?_⟩
        funext g
        exact (trace_translate r (D ^ n) p.1 g p.2).symm
      exact Submodule.mul_mem_mul hm (hfW p)

end Langlands.Stabilization.Geometric
