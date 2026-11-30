import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BaseChange.PseudoCoefficient
import Langlands.Representation.Hecke.IntegratedConvolution

/-!
# Central translates and fibre slices of twisted traces

For an admissible representation `ρ` of a locally compact totally disconnected group `G`, a
linear endomorphism `A` of its space and a left Haar measure `μ`, the twisted distribution
`f ↦ tr (ρ(f) ∘ A)` of `Langlands.BaseChange.twistedDistribution` satisfies:

* `twistedDistribution_leftTranslate_of_smul`: if `ρ(z)` is the scalar `c`, the left translate
  `x ↦ f (z⁻¹ x)` of `f` has twisted trace `c · tr (ρ(f) ∘ A)`;
* for a locally constant function `d : G → ℤ`, the slices `sliceTest d k f = 1_{d = k} · f`
  are test functions, only finitely many are nonzero, and they add up to `f`
  (`exists_finset_sliceTest`); a linear functional is the sum of its values on the slices, and
  multiplication by a locally constant function that is constant on the fibres of `d` acts on
  the slices by scalars (`apply_multiplyTest_eq_sum_slice`);
* left translation by an element `z` with `d (z⁻¹ x) = d x - e` moves the slice `k - e` to the
  slice `k` (`sliceTest_leftTranslate`).
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis

universe uG uV

section Slices

variable {G : Type uG} [TopologicalSpace G]

/-- The indicator `1_{d = k}` of a fibre of a locally constant function `d : G → ℤ`, as a
locally constant complex function. -/
def fibreIndicator (d : G → ℤ) (hd : IsLocallyConstant d) (k : ℤ) : LocallyConstant G ℂ :=
  ⟨fun g => if d g = k then 1 else 0, hd.comp fun m => if m = k then (1 : ℂ) else 0⟩

@[simp]
theorem fibreIndicator_apply (d : G → ℤ) (hd : IsLocallyConstant d) (k : ℤ) (g : G) :
    fibreIndicator d hd k g = if d g = k then 1 else 0 := rfl

/-- The slice `1_{d = k} · f` of a test function along a fibre of `d`. -/
def sliceTest (d : G → ℤ) (hd : IsLocallyConstant d) (k : ℤ) (f : SchwartzBruhat G) :
    SchwartzBruhat G :=
  Distribution.multiplyTest (fibreIndicator d hd k) f

@[simp]
theorem sliceTest_apply (d : G → ℤ) (hd : IsLocallyConstant d) (k : ℤ) (f : SchwartzBruhat G)
    (g : G) : sliceTest d hd k f g = if d g = k then f g else 0 := by
  change (if d g = k then (1 : ℂ) else 0) * f g = _
  split_ifs <;> simp

/-- Only finitely many slices of a test function are nonzero, and they add up to it. -/
theorem exists_finset_sliceTest (d : G → ℤ) (hd : IsLocallyConstant d) (f : SchwartzBruhat G) :
    ∃ s : Finset ℤ, (∀ k ∉ s, sliceTest d hd k f = 0) ∧
      f = ∑ k ∈ s, sliceTest d hd k f := by
  classical
  have hcpt : IsCompact (d '' Function.support (f : G → ℂ)) :=
    (Hecke.TestFunction.isCompact_support f).image hd.continuous
  let s : Finset ℤ := hcpt.finite_of_discrete.toFinset
  have hmem : ∀ g, f g ≠ 0 → d g ∈ s := fun g hg =>
    (Set.Finite.mem_toFinset _).mpr ⟨g, hg, rfl⟩
  refine ⟨s, fun k hk => ?_, ?_⟩
  · apply Hecke.TestFunction.ext
    intro g
    rw [sliceTest_apply]
    split_ifs with h
    · by_contra hne
      exact hk (h ▸ hmem g hne)
    · rfl
  · apply Hecke.TestFunction.ext
    intro g
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [sliceTest_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hmem g hne)

/-- A linear functional is the sum of its values on the slices. -/
theorem apply_eq_sum_sliceTest (Θ : SchwartzBruhat G →ₗ[ℂ] ℂ) (d : G → ℤ)
    (hd : IsLocallyConstant d) (f : SchwartzBruhat G) {s : Finset ℤ}
    (hs : f = ∑ k ∈ s, sliceTest d hd k f) :
    Θ f = ∑ k ∈ s, Θ (sliceTest d hd k f) := by
  conv_lhs => rw [hs]
  rw [map_sum]

/-- Multiplication by a function that is constant on each fibre of `d` acts on slices by the
corresponding constants. -/
theorem multiplyTest_sliceTest (d : G → ℤ) (hd : IsLocallyConstant d)
    (c : LocallyConstant G ℂ) (a : ℤ → ℂ) (hc : ∀ g, c g = a (d g)) (k : ℤ)
    (f : SchwartzBruhat G) :
    Distribution.multiplyTest c (sliceTest d hd k f) = a k • sliceTest d hd k f := by
  apply Hecke.TestFunction.ext
  intro g
  change c g * sliceTest d hd k f g = a k * sliceTest d hd k f g
  rw [sliceTest_apply, hc]
  split_ifs with h
  · rw [h]
  · simp

/-- Evaluation of a linear functional on `c · f`, for `c` constant on the fibres of `d`. -/
theorem apply_multiplyTest_eq_sum_slice (Θ : SchwartzBruhat G →ₗ[ℂ] ℂ) (d : G → ℤ)
    (hd : IsLocallyConstant d) (c : LocallyConstant G ℂ) (a : ℤ → ℂ)
    (hc : ∀ g, c g = a (d g)) (f : SchwartzBruhat G) {s : Finset ℤ}
    (hs : f = ∑ k ∈ s, sliceTest d hd k f) :
    Θ (Distribution.multiplyTest c f) = ∑ k ∈ s, a k * Θ (sliceTest d hd k f) := by
  conv_lhs => rw [hs]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [multiplyTest_sliceTest d hd c a hc, map_smul, smul_eq_mul]

end Slices

section Translate

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation moves slices: if `d (z⁻¹ x) = d x - e` for all `x`, the slice `k` of the
translate of `f` by `z` is the translate of the slice `k - e` of `f`. -/
theorem sliceTest_leftTranslate (d : G → ℤ) (hd : IsLocallyConstant d) {z : G} {e : ℤ}
    (hz : ∀ x, d (z⁻¹ * x) = d x - e) (k : ℤ) (f : SchwartzBruhat G) :
    sliceTest d hd k (Hecke.TestFunction.leftTranslate z f) =
      Hecke.TestFunction.leftTranslate z (sliceTest d hd (k - e) f) := by
  apply Hecke.TestFunction.ext
  intro x
  rw [sliceTest_apply, Hecke.TestFunction.leftTranslate_apply,
    Hecke.TestFunction.leftTranslate_apply, sliceTest_apply, hz]
  congr 1
  exact propext ⟨fun h => by rw [h], fun h => by linarith⟩

end Translate

section Trace

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulLeftInvariant] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)

/-- The twisted trace depends on the test function only through its integrated operator. -/
theorem twistedDistribution_eq_of_integratedAction_eq {f g : SchwartzBruhat G}
    (h : Hecke.integratedAction μ ρ hρ.1 f = Hecke.integratedAction μ ρ hρ.1 g) :
    twistedDistribution μ ρ hρ A f = twistedDistribution μ ρ hρ A g := by
  rw [twistedDistribution_apply, twistedDistribution_apply]
  congr 1
  apply Subtype.ext
  change Hecke.integratedAction μ ρ hρ.1 f ∘ₗ A = Hecke.integratedAction μ ρ hρ.1 g ∘ₗ A
  rw [h]

/-- If `ρ(z)` is the scalar `c`, the left translate `x ↦ f (z⁻¹ x)` has twisted trace
`c · tr (ρ(f) ∘ A)`. -/
theorem twistedDistribution_leftTranslate_of_smul {z : G} {c : ℂ} (hz : ∀ v, ρ z v = c • v)
    (f : SchwartzBruhat G) :
    twistedDistribution μ ρ hρ A (Hecke.TestFunction.leftTranslate z f) =
      c * twistedDistribution μ ρ hρ A f := by
  rw [twistedDistribution_eq_of_integratedAction_eq μ ρ hρ A (g := c • f), map_smul,
    smul_eq_mul]
  ext v
  rw [Hecke.integratedAction_leftTranslate, hz, map_smul, LinearMap.smul_apply]

/-- The central case of `twistedDistribution_leftTranslate_of_smul`. -/
theorem twistedDistribution_leftTranslate_of_hasCentralCharacterRep
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacterRep ρ χ) (z : Subgroup.center G)
    (f : SchwartzBruhat G) :
    twistedDistribution μ ρ hρ A (Hecke.TestFunction.leftTranslate (z : G) f) =
      (χ z : ℂ) * twistedDistribution μ ρ hρ A f :=
  twistedDistribution_leftTranslate_of_smul μ ρ hρ A (hχ z) f

end Trace

end Langlands.BaseChange
