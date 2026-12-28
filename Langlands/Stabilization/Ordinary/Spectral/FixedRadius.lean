import Langlands.Stabilization.Global.HeckeRegroup
import Langlands.Stabilization.Spectral.AdelicTraceDeterminationProof

/-! # Radius projections on an adelic spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- Keep the irreducibles whose infinitesimal character has imaginary size `t`. -/
def project (t : ℝ) (a : I → ℂ) : I → ℂ :=
  {i | N.imaginarySize (S.infinitesimal i) = t}.indicator a

/-- Sum whole infinitesimal-character traces on the fibre of the size function. -/
def trace (t : ℝ) (a : I → ℂ) (f : D.Test) : ℂ :=
  Langlands.Stabilization.Global.HeckeRegroup.piece S N a t f

theorem part_project (a : I → ℂ) (V : Finset (FinitePlace F)) {ν : InfChar}
    (c : K.Character V) {t : ℝ} (hν : N.imaginarySize ν = t) :
    S.part (project S N t a) V ν c = S.part a V ν c := by
  funext i
  by_cases hi : S.infinitesimal i = ν <;>
    simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, project,
      Set.indicator_apply, hi, hν]

theorem traceAt_project (t : ℝ) (a : I → ℂ) (f : D.Test) (ν : InfChar) :
    S.traceAt (project S N t a) ν f =
      (N.imaginarySize ⁻¹' {t}).indicator (fun ξ => S.traceAt a ξ f) ν := by
  by_cases hν : N.imaginarySize ν = t
  · rw [Set.indicator_of_mem (show ν ∈ N.imaginarySize ⁻¹' {t} from hν)]
    apply tsum_congr
    intro i
    by_cases hi : S.infinitesimal i = ν <;>
      simp [AdelicSpectrum.infinitesimalPart, project, hi, hν]
  · rw [Set.indicator_of_notMem (show ν ∉ N.imaginarySize ⁻¹' {t} from hν)]
    have hz (i : I) : S.infinitesimalPart (project S N t a) ν i = 0 := by
      by_cases hi : S.infinitesimal i = ν <;>
        simp [AdelicSpectrum.infinitesimalPart, project, hi, hν]
    simp [AdelicSpectrum.traceAt, hz]

theorem trace_project (t : ℝ) (a : I → ℂ) : S.trace (project S N t a) = trace S N t a := by
  funext f
  change S.trace (project S N t a) f = ∑' ν : N.imaginarySize ⁻¹' {t}, S.traceAt a ν.val f
  unfold AdelicSpectrum.trace
  rw [tsum_subtype (N.imaginarySize ⁻¹' {t}) (fun ν => S.traceAt a ν f)]
  exact tsum_congr (traceAt_project S N t a f)

variable {S N} {a b : I → ℂ}

theorem semiFinite (ha : S.IsSemiFinite N a) (t : ℝ) :
    S.IsSemiFinite N (project S N t a) := by
  have hs {i : I} (hi : project S N t a i ≠ 0) : a i ≠ 0 :=
    (Set.indicator_apply_ne_zero.mp hi).2
  have hp {V : Finset (FinitePlace F)} {ν : InfChar} {c : K.Character V} {i : I}
      (hi : S.part (project S N t a) V ν c i ≠ 0) : S.part a V ν c i ≠ 0 := by
    obtain ⟨hc, he, hi'⟩ := S.part_ne_zero.mp hi
    exact S.part_ne_zero.mpr ⟨hc, he, hs hi'⟩
  constructor
  · exact fun i hi => ha.hermitian i (hs hi)
  · intro T
    obtain ⟨R, hr, h⟩ := ha.real_bound T
    exact ⟨R, hr, fun i hi => h i (hs hi)⟩
  · intro V hV R hR T J hJ
    apply (ha.finite_labels V hV R hR T J hJ).subset
    rintro s ⟨hR', i, hi, ht, hj⟩
    exact ⟨hR', i, hp hi, ht, hj⟩
  · intro V hV ν c T
    exact (ha.finite_at_label V hV ν c T).subset fun _ hi => ⟨hp hi.1, hi.2⟩
  · intro ν T
    exact (ha.finite_at_types ν T).subset fun _ hi => ⟨hs hi.1, hi.2⟩
  · intro T f ht
    simp_rw [traceAt_project]
    exact ((ha.absolute T f ht).of_norm.indicator _).norm

/-- The regrouping uses only absolute convergence over infinitesimal characters. -/
theorem sum_trace (ha : S.IsSemiFinite N a) (f : D.Test) :
    HasSum (fun t => trace S N t a f) (S.trace a f) := by
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  exact (ha.absolute T f ht).of_norm.hasSum.tsum_fiberwise N.imaginarySize

/-- Only equality on this one radius is imposed on the test distributions. -/
theorem determines (ha : S.IsSemiFinite N a) (hb : S.IsSemiFinite N b)
    (peaks : S.AdmitsPeaks N Set.univ) (t : ℝ) :
    AgreeOnUnitTests K (trace S N t a) (trace S N t b) ↔
      ∀ i, N.imaginarySize (S.infinitesimal i) = t → a i = b i := by
  rw [← trace_project, ← trace_project,
    (adelicTraceDetermination S N _ _ (semiFinite ha t) (semiFinite hb t)).2.2 peaks]
  constructor
  · intro h i hi
    simpa [project, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : N.imaginarySize (S.infinitesimal i) = t
    · simp [project, hi, h i hi]
    · simp [project, hi]

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius
