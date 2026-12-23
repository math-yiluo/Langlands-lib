import Langlands.Endoscopy.EllipticSL2.SimultaneousImage
import Langlands.Endoscopy.EllipticSL2.GeometricMeasure

/-! # Diagonal conjugation differences preserve regular elliptic stable integrals -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] {d : F} [Fact (¬ IsSquare d)]
  {z : Torus d} {u : Fˣ} [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F)))

/-- The sum of the two ambient integrals as a linear functional on group tests. -/
def ellipticSumLinear [IsFiniteMeasureOnCompacts μ] (u : Fˣ) (hz : z.val.val.im ≠ 0) :
    SchwartzBruhat (SL(2, F)) →ₗ[ℂ] ℂ where
  toFun f := ellipticSum μ u z f
  map_add' f g := by
    change ellipticSum μ u z (fun δ => f δ + g δ) = _
    have he (i : Bool) : groupOrbit μ (fun δ => f δ + g δ) (orbitRep z u i) =
        groupOrbit μ f (orbitRep z u i) + groupOrbit μ g (orbitRep z u i) :=
      integral_add (integrable_groupOrbit μ hz u i f.continuous f.hasCompactSupport)
        (integrable_groupOrbit μ hz u i g.continuous g.hasCompactSupport)
    simp only [ellipticSum, he]
    abel
  map_smul' c f := by
    change ellipticSum μ u z (fun δ => c * f δ) = c * ellipticSum μ u z f
    have he (δ : SL(2, F)) : groupOrbit μ (fun δ => c * f δ) δ = c * groupOrbit μ f δ :=
      integral_const_mul c _
    simp only [ellipticSum, he, mul_add]

variable [CharZero F] [μ.IsHaarMeasure] {f f₀ : SchwartzBruhat (SL(2, F))}

theorem ellipticSum_eq_of_sub_mem (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
    (hu : u ∉ normSubgroup d) (hf : f - f₀ ∈ differences dilateTest) :
    ellipticSum μ u z f = ellipticSum μ u z f₀ := by
  have h := differences_le_ker dilateTest (ellipticSumLinear μ u hz)
    (fun a g => ellipticSum_dilate μ hl hu hz a g) hf
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact h

namespace Geometric

open StableOrbit

variable (K : Type) [Field K] [Algebra F K] [IsGalois F K] [IsAlgClosed K]
  [MeasurableSpace (Torus d)] {dt : Measure (Torus d)} {ν : OrbitMeasures z u}

omit [μ.IsHaarMeasure] in
theorem stable_eq_ellipticSum (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
    (hu : u ∉ normSubgroup d) (h : CompatibleOrbits μ dt ν) (g : SchwartzBruhat (SL(2, F))) :
    letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
    stableOrbitalIntegral _ _ (family K hl hz hu ν) (test K g) =
      ellipticSum μ u z g / (dt.real Set.univ : ℂ) := by
  let _ := Finite.of_equiv Bool (twoClasses K hl hz hu)
  rw [stable_sum K hl hz hu ν g, h.orbitValue_eq hz g.continuous g.hasCompactSupport,
    h.orbitValue_eq hz g.continuous g.hasCompactSupport, ← add_div]
  rfl

theorem stable_eq_of_sub_mem (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
    (hu : u ∉ normSubgroup d) (h : CompatibleOrbits μ dt ν)
    (hf : f - f₀ ∈ differences dilateTest) :
    letI := Finite.of_equiv Bool (twoClasses K hl hz hu)
    stableOrbitalIntegral _ _ (family K hl hz hu ν) (test K f) =
      stableOrbitalIntegral _ _ (family K hl hz hu ν) (test K f₀) := by
  let _ := Finite.of_equiv Bool (twoClasses K hl hz hu)
  rw [stable_eq_ellipticSum μ K hl hz hu h, stable_eq_ellipticSum μ K hl hz hu h,
    ellipticSum_eq_of_sub_mem μ hl hz hu hf]

end Geometric
end Langlands.Endoscopy.EllipticSL2
