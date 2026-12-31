import Langlands.Stabilization.Local.WeightedPadic.TwistIdentity
import Langlands.Stabilization.Local.SpectralMeasureProof

/-! # Comparing rational intertwiners at translated arguments -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open Spectral
open scoped ComplexTwist

universe v
variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

namespace ComplexTwist

omit [Module ℝ E] in
theorem continuous_mul_right (u : ComplexTwist Λ) :
    Continuous (fun z : ComplexTwist Λ => z * u) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro x
  exact ((continuous_apply x).comp (show Continuous (twistValues (Λ := Λ)) from
    continuous_induced_dom)).mul (continuous_const (y := twistValues u x))

omit [Module ℝ E] in
private theorem cancel (z u : ComplexTwist Λ) : z * u⁻¹ * u = z := by
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, inv_mul_cancel_right]

omit [Module ℝ E] in
theorem interior_translate {u z : ComplexTwist Λ} {A B : Set (ComplexTwist Λ)}
    (h : ∀ z ∈ A, z * u ∈ B) (hz : z ∈ interior A) : z * u ∈ interior B := by
  apply mem_interior_iff_mem_nhds.mpr
  have hh : (z * u) * u⁻¹ ∈ interior A := by
    have hcancel : z * u * u⁻¹ = z := by
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel_right]
    rwa [hcancel]
  filter_upwards [(continuous_mul_right u⁻¹).continuousAt
    (isOpen_interior.mem_nhds hh)] with y hy
  simpa only [cancel] using h (y * u⁻¹) (interior_subset hy)

theorem unitary_add (s t : RealTorus Λ) : unitary (s + t) = unitary s * unitary t := by
  ext x
  exact phase_add x s t

end ComplexTwist

namespace IntertwinerFraction

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {H K G L : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup L] [NormedSpace ℂ L]

private def translateSeries (t : RealTorus Λ) (P : Λ →₀ V) : Λ →₀ V where
  support := P.support
  toFun x := phase x t • P x
  mem_support_toFun x := by
    have hn : phase x t ≠ 0 := Complex.exp_ne_zero _
    rw [Finsupp.mem_support_iff]
    exact ⟨fun h => smul_ne_zero hn h, fun h hp => h (by rw [hp, smul_zero])⟩

private theorem laurent_translate (t : RealTorus Λ) (P : Λ →₀ V) (z : ComplexTwist Λ) :
    laurent (translateSeries t P) (twistValues z) =
      laurent P (twistValues (z * ComplexTwist.unitary t)) := by
  unfold laurent Finsupp.sum
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (mul_smul (twistValues z x) (phase x t) (P x)).symm

private def translate (A : IntertwinerFraction Λ H K) (t : RealTorus Λ) :
    IntertwinerFraction Λ H K := ⟨translateSeries t A.num, translateSeries t A.den⟩

private theorem value_translate (A : IntertwinerFraction Λ H K) (t : RealTorus Λ)
    (z : ComplexTwist Λ) : (A.translate t).value (twistValues z) =
      A.value (twistValues (z * ComplexTwist.unitary t)) := by
  simp only [value, translate, laurent_translate]

/-- Continue a comparison on an open set of complex twists to all parameters
where both fractions are defined, allowing a fixed imaginary translation. -/
theorem compare_translated [FiniteDimensional ℂ L] (hl : FullLattice Λ)
    (A : IntertwinerFraction Λ H K) (B : IntertwinerFraction Λ G L)
    (t : RealTorus Λ) (i : H →L[ℂ] G) (j : K →L[ℂ] L) (c : ℂ)
    {a b : ComplexTwist Λ} (ha : laurent A.den (twistValues a) ≠ 0)
    (hb : laurent B.den (twistValues b) ≠ 0)
    (he : ∀ᶠ z in 𝓝 b, laurent A.den (twistValues (z * ComplexTwist.unitary t)) ≠ 0 →
      laurent B.den (twistValues z) ≠ 0 → ∀ x,
        j (A.value (twistValues (z * ComplexTwist.unitary t)) x) = c • B.value (twistValues z) (i x))
    (s : RealTorus Λ) (hs : s + t ∈ A.regular) (hs' : s ∈ B.regular) (x : H) :
    j (A.imaginary (s + t) x) = c • B.imaginary s (i x) := by
  let U := ComplexTwist.unitary t
  let D := A.translate t
  have hd (z : ComplexTwist Λ) : laurent D.den (twistValues z) =
      laurent A.den (twistValues (z * U)) := laurent_translate t A.den z
  have ha' : laurent D.den (twistValues (a * U⁻¹)) ≠ 0 := by
    rwa [hd, ComplexTwist.cancel]
  have hg : ∀ᶠ z in 𝓝 b, laurent D.den (twistValues z) ≠ 0 →
      ∀ x, j (D.value (twistValues z) x) = c • B.value (twistValues z) (i x) := by
    filter_upwards [he, (ComplexTwist.continuous_laurent B.den).continuousAt.eventually_ne hb]
      with z hz hB hD x
    rw [value_translate]
    exact hz ((hd z) ▸ hD) hB x
  obtain ⟨z, hz, hdz⟩ := ComplexTwist.exists_nearby hl D.den ha'
    (inter_mem hg.eventually_nhds
      ((ComplexTwist.continuous_laurent B.den).continuousAt.eventually_ne hb))
  have hw : ∀ᶠ w in 𝓝 z, laurent D.den (twistValues w) ≠ 0 ∧
      laurent B.den (twistValues w) ≠ 0 ∧
      ∀ x, j (D.value (twistValues w) x) = c • B.value (twistValues w) (i x) := by
    filter_upwards [hz.1, (ComplexTwist.continuous_laurent D.den).continuousAt.eventually_ne hdz,
      (ComplexTwist.continuous_laurent B.den).continuousAt.eventually_ne hz.2] with w hw hw' hw''
    exact ⟨hw', hw'', hw hw'⟩
  have hu : ComplexTwist.unitary s * U = ComplexTwist.unitary (s + t) :=
    (ComplexTwist.unitary_add s t).symm
  have hds : laurent D.den (twistValues (ComplexTwist.unitary s)) ≠ 0 := by
    rw [hd, hu]
    exact hs.1
  have h := D.compare_values hl B i j c hw (ComplexTwist.unitary s) hds hs'.1 x
  rw [value_translate, ← ComplexTwist.unitary_add] at h
  exact h

end IntertwinerFraction
end Langlands.Stabilization.Local.WeightedPadic
