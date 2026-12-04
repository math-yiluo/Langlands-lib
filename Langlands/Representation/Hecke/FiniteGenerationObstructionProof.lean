import Langlands.Representation.Hecke.FiniteGenerationObstructionStatement
import Langlands.Representation.Hecke.MassIndicatorProducts

/-!
# Proof of the support obstruction to finite generation

The theorem `finiteGenerationObstruction` proves `FiniteGenerationObstructionStatement`.
For a finite family `D`, the escape hypothesis applied to `K` times the union of the
supports of the `D i` gives a point `p * k * q` at which every product `a c * D i`,
`c ∈ C`, vanishes. Multiplicativity makes `A` the span of the `a c`, so evaluation at
that point vanishes on the span of the products `b * D i`, `b ∈ A`, while the element
`a p * a q` of `M` is nonzero there.
-/

open MeasureTheory
open scoped Pointwise

namespace Langlands.Hecke.HeckeAlgebra.Corner

open TestFunction

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (K : OpenSubgroup G)
  (hK : IsCompact (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure]

/-- The convolution of the mass-one indicators of `KpK` and `KqK` is nonzero at `x`
whenever some `y ∈ KpK` has `y⁻¹ * x ∈ KqK`. -/
private theorem product_apply_ne_zero {p q x y : G}
    (hy : y ∈ doubleCosetSet K p) (hz : y⁻¹ * x ∈ doubleCosetSet K q) :
    (massIndicator K hK μ p * massIndicator K hK μ q) x ≠ 0 := by
  let U := doubleCosetSet K p ∩ (fun w : G => w⁻¹ * x) ⁻¹' doubleCosetSet K q
  have hUopen : IsOpen U := (isOpen_doubleCosetSet K p).inter
    ((isOpen_doubleCosetSet K q).preimage (continuous_inv.mul continuous_const))
  have hUcompact : IsCompact U := (isCompact_doubleCosetSet K hK p).of_isClosed_subset
    ((isClopen_doubleCosetSet K hK p).isClosed.inter
      ((isClopen_doubleCosetSet K hK q).isClosed.preimage
        (continuous_inv.mul continuous_const))) Set.inter_subset_left
  have hUpos : 0 < μ.real U := ENNReal.toReal_pos
    (ne_of_gt (hUopen.measure_pos μ ⟨y, hy, hz⟩)) hUcompact.measure_ne_top
  let c : ℂ := (μ.real (doubleCosetSet K p) : ℂ)⁻¹ *
    (μ.real (doubleCosetSet K q) : ℂ)⁻¹
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero (doubleCosetSet_complex_mass_ne_zero K hK μ p))
    (inv_ne_zero (doubleCosetSet_complex_mass_ne_zero K hK μ q))
  have hintegrand (w : G) :
      massIndicator K hK μ p w * massIndicator K hK μ q (w⁻¹ * x) =
        U.indicator (fun _ => c) w := by
    rw [massIndicator_apply, massIndicator_apply]
    by_cases hw : w ∈ doubleCosetSet K p <;>
      by_cases hw' : w⁻¹ * x ∈ doubleCosetSet K q <;>
      simp [Set.indicator, U, c, hw, hw']
  rw [mul_apply]
  simp_rw [hintegrand]
  rw [integral_indicator_const _ hUopen.measurableSet, Complex.real_smul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hUpos)) hc

/-- Escaping products of the generators rule out finite left generation. -/
theorem finiteGenerationObstruction : FiniteGenerationObstructionStatement.{u} := by
  intro G _ _ _ _ _ _ K hK μ _ C S a A M hmul hescape
  rintro ⟨n, D, hD⟩
  let supports : Set G := ⋃ i, Function.support (fun g => D i g)
  have hSupports : IsCompact supports := isCompact_iUnion fun i =>
    TestFunction.isCompact_support (toHeckeAlgebra μ K hK (D i) :
      HarmonicAnalysis.SchwartzBruhat G)
  obtain ⟨p, hp, q, hq, k, hk, hout⟩ :=
    hescape ((K : Set G) * supports) (hK.mul hSupports)
  let x := p * k * q
  change x ∉ (K : Set G) * (C : Set G) * ((K : Set G) * supports) at hout
  have hVanish (c : G) (hc : c ∈ C) (i : Fin n) : (a c * D i) x = 0 := by
    by_contra hne
    obtain ⟨y, hy, z, hz, hyz⟩ := TestFunction.support_convolutionIntegral_subset μ
      (toHeckeAlgebra μ K hK (a c) : HarmonicAnalysis.SchwartzBruhat G)
      (toHeckeAlgebra μ K hK (D i) : HarmonicAnalysis.SchwartzBruhat G) hne
    have hy' : y ∈ doubleCosetSet K c := by
      by_contra hy'
      exact hy (massIndicator_apply_of_notMem K hK μ hy')
    obtain ⟨l, hl, r, hr, rfl⟩ := (mem_doubleCosetSet K c y).mp hy'
    exact hout ⟨l * c, ⟨l, hl, c, hc, rfl⟩, r * z,
      ⟨r, hr, z, Set.mem_iUnion.2 ⟨i, hz⟩, rfl⟩, by simpa [mul_assoc] using hyz⟩
  let indicators : Submonoid (Corner μ K hK) :=
    { carrier := a '' (C : Set G)
      one_mem' := ⟨1, C.one_mem, massIndicator_one K hK μ⟩
      mul_mem' := by
        rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
        exact ⟨c * d, C.mul_mem hc hd, (hmul c hc d hd).symm⟩ }
  have hAspan : A.toSubmodule = Submodule.span ℂ (a '' (C : Set G)) := by
    have hAdjoin : A = Algebra.adjoin ℂ (indicators : Set (Corner μ K hK)) := rfl
    have hCarrier : (indicators : Set (Corner μ K hK)) = a '' (C : Set G) := rfl
    rw [hAdjoin, Algebra.adjoin_eq_span, Submonoid.closure_eq, hCarrier]
  let evaluate := evalLinear K hK μ x
  have hAVanish (i : Fin n) (b : Corner μ K hK) (hb : b ∈ A) : (b * D i) x = 0 := by
    let mulAndEval := evaluate.comp (LinearMap.mulRight ℂ (D i))
    have hle : A.toSubmodule ≤ mulAndEval.ker := by
      rw [hAspan, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      exact hVanish c hc i
    exact hle hb
  have hSpan : Submodule.span ℂ {y | ∃ b ∈ A, ∃ i, y = b * D i} ≤ evaluate.ker := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨b, hb, i, hy⟩ := hy
    change evaluate y = 0
    rw [hy]
    exact hAVanish i b hb
  have hInM : a p * a q ∈ M :=
    M.mul_mem (Algebra.subset_adjoin ⟨p, hp, rfl⟩) (Algebra.subset_adjoin ⟨q, hq, rfl⟩)
  have hy : p * k ∈ doubleCosetSet K p :=
    (mem_doubleCosetSet K p _).mpr ⟨1, K.one_mem, k, hk, by simp⟩
  have hz : (p * k)⁻¹ * x ∈ doubleCosetSet K q := by
    change (p * k)⁻¹ * (p * k * q) ∈ doubleCosetSet K q
    rw [inv_mul_cancel_left]
    exact mem_doubleCosetSet_self K q
  exact product_apply_ne_zero K hK μ hy hz (hSpan (hD _ hInM))

end Langlands.Hecke.HeckeAlgebra.Corner
