import Langlands.Stabilization.Ordinary.Spectral.FixedRadius
import Langlands.Stabilization.Spectral.AdelicTransferRealizationProof
import Langlands.Stabilization.Spectral.AdelicStableProjectionProof
import Langlands.Stabilization.Spectral.AdelicStableDiscrete

/-! # Pulling an imaginary radius back along infinitesimal transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w v' w'

private theorem regroup {X Y : Type*} (d : X → Y) (r : Y → ℝ) (t : ℝ)
    {a : X → ℂ} (h : Summable a) :
    (∑' y : r ⁻¹' {t}, ∑' x : d ⁻¹' {y.val}, a x.val) =
      ∑' x : (r ∘ d) ⁻¹' {t}, a x.val := by
  let U := (r ∘ d) ⁻¹' {t}
  rw [tsum_subtype U a, ← ((h.indicator U).hasSum.tsum_fiberwise d).tsum_eq,
    tsum_subtype (r ⁻¹' {t}) (fun y => ∑' x : d ⁻¹' {y}, a x.val)]
  apply tsum_congr
  intro y
  by_cases hy : y ∈ r ⁻¹' {t}
  · rw [Set.indicator_of_mem hy]
    apply tsum_congr
    intro x
    have hx : d x.val = y := x.property
    exact (Set.indicator_of_mem (show x.val ∈ U from by
      change r (d x.val) = t
      rw [hx]
      exact hy) a).symm
  · rw [Set.indicator_of_notMem hy]
    have hz (x : d ⁻¹' {y}) : U.indicator a x.val = 0 := by
      apply Set.indicator_of_notMem
      have hx : d x.val = y := x.property
      change r (d x.val) ≠ t
      rw [hx]
      exact hy
    simp only [hz, tsum_zero]

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} (P : DiscreteSource.{v,w,v',w'} S)
  (N : AdelicSpectralNorms D)

/-- The source trace selected by the imaginary size of the *target* character. -/
def transported (t : ℝ) (g : P.twist.Test) : ℂ :=
  ∑' ξ : (N.imaginarySize ∘ P.rows.dest) ⁻¹' {t}, P.spectrum.traceAt P.stable ξ.val g

variable {P N}

theorem sum_transported (h : P.Inputs N) (g : P.twist.Test) :
    HasSum (fun t => transported P N t g) (P.spectrum.trace P.stable g) := by
  obtain ⟨T, ht⟩ := (adelicTestTypes P.twist P.levels).2.1 g
  exact (h.induction.1.absolute T g ht).of_norm.hasSum.tsum_fiberwise
    (N.imaginarySize ∘ P.rows.dest)

/-- Equality of radii need only hold at source constituents with nonzero coefficient. -/
theorem source_radius (compat : ∀ i, P.stable i ≠ 0 →
    N.imaginarySize (P.rows.dest (P.spectrum.infinitesimal i)) =
      P.norms.imaginarySize (P.spectrum.infinitesimal i)) (t : ℝ) (g : P.twist.Test) :
    transported P N t g = trace P.spectrum P.norms t P.stable g := by
  change transported P N t g = ∑' ξ : P.norms.imaginarySize ⁻¹' {t}, P.spectrum.traceAt P.stable ξ.val g
  unfold transported
  rw [tsum_subtype _ (fun ξ => P.spectrum.traceAt P.stable ξ g),
    tsum_subtype _ (fun ξ => P.spectrum.traceAt P.stable ξ g)]
  apply tsum_congr
  intro ξ
  by_cases hs : ∃ i, P.spectrum.infinitesimalPart P.stable ξ i ≠ 0
  · obtain ⟨i, hi⟩ := hs
    obtain ⟨he, ha⟩ := P.spectrum.infinitesimalPart_ne_zero.mp hi
    have hc := compat i ha
    rw [he] at hc
    simp only [Set.indicator_apply, Set.mem_preimage, Function.comp_apply,
      Set.mem_singleton_iff, hc]
  · push Not at hs
    simp [Set.indicator_apply, AdelicSpectrum.traceAt, hs]

/-- Transfer at a single radius is independent of the chosen matching lift. -/
theorem on_match (h : P.Inputs N) {V : Finset (FinitePlace F)} (hV : ram ⊆ V)
    {f : D.Test} {g : P.twist.Test} (hm : P.tests.IsMatch V f g) (t : ℝ) :
    trace S N t P.rows.total f = transported P N t g := by
  have he := (adelicTransferRealization P.tests P.rows P.norms N P.stable h.induction
    h.bounds h.coherent h.comparison).2.2 V hV f g hm
  obtain ⟨T, ht⟩ := (adelicTestTypes P.twist P.levels).2.1 g
  exact (tsum_congr (fun ν : N.imaginarySize ⁻¹' {t} => (he ν.val).1)).trans
    (regroup P.rows.dest N.imaginarySize t (h.induction.1.absolute T g ht).of_norm)

/-- Stability at one level follows from stability of the source pair projections there. -/
theorem stable_transported (h : P.Inputs N) {V : Finset (FinitePlace F)}
    (hV : P.places ⊆ V) (hp : ∀ ξ c, P.stability.StableAt P.levels V
      (P.spectrum.trace (P.spectrum.part P.stable V ξ c))) (t : ℝ) :
    P.stability.StableAt P.levels V (transported P N t) := by
  intro g hg
  have hu : IsUnitOff P.levels.L V g.val := by
    obtain ⟨k, hd, _⟩ := hg
    exact (adelicStableProjection P.spectrum P.stability P.norms P.stable V hV).1 k g hd
  have he (ξ) : P.spectrum.traceAt P.stable ξ g = 0 := by
    have hx := ((adelicUnitSum P.spectrum P.norms P.stable h.induction.1 g).2 V hV hu).2.1 ξ
    rw [← hx.2.tsum_eq]
    simp only [fun c => hp ξ c g hg, tsum_zero]
  simp only [transported, he, tsum_zero]

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
