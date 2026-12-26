import Langlands.Stabilization.Spectral.AdelicDiscreteStability
import Langlands.Stabilization.Spectral.AdelicTraceReductionProof
import Langlands.Stabilization.Spectral.AdelicStableProjectionProof

/-! # The inner induction step for the stable discrete distribution -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

namespace AdelicDiscreteModel

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {M : AdelicDiscreteModel D} {N : AdelicSpectralNorms D} {d : I → ℂ}
  {V : Finset (FinitePlace F)} {f g : D.Test}

/-- On a lift, the height coefficient at the origin is the unshifted trace
of the original test: the frequency profile integrates to one. -/
theorem IsLift.atHeight_zero (h : M.IsLift K V f g)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) :
    M.atHeight K V ν c g 0 = M.value K V ν c f 0 := by
  obtain ⟨φ, _, hφ, hval⟩ := h
  unfold atHeight
  rw [NormalizedDiscrete.coefficient_zero]
  change (∫ p, M.value K V ν c g p) = _
  simp_rw [hval ν c]
  rw [integral_mul_const, hφ, one_mul]

/-- The ordered sum of the normalized operator traces at frequency zero is
the trace of the realized combination on a test with units outside `V`. -/
theorem Realizes.hasSum (h : M.Realizes K S N d) (hV : ram ⊆ V) (hf : IsUnitOff K.L V f.val) :
    HasSum (fun ν => ∑' c, M.value K V ν c f 0) (S.trace d f) := by
  refine (((adelicUnitSum S N d h.1 f).2 V hV hf).2.2.2).congr_fun fun ν => ?_
  exact tsum_congr fun c => (h.2 V hV ν c f).2.symm

end AdelicDiscreteModel

/-- MW X.5.8, the inner quasi-split step: stability and semi-finiteness of the
discrete subtraction, its projections and its trace description. -/
theorem adelicDiscreteStability : AdelicDiscreteStabilityStatement.{v,w,v',w',u} := by
  intro hd F _ _ G _ _ _ D K ram I S B A M N d hm h he H hg X hw hi hx
  let b := B.stableCoefficients A d
  let SI := B.stableDiscrete A (S.trace d)
  obtain ⟨hb, ht, hp⟩ := (adelicDiscreteDecomposition B N h).2.2.2 A d (S.trace d) he hm.1 rfl
  have hs : ∀ V, ram ⊆ V → A.StableAt K V SI := by
    intro V hV f hf
    have hu : IsUnitOff K.L V f.val := by
      obtain ⟨k, hk, _⟩ := hf
      exact hk.isUnitOff
    obtain ⟨h₁, h₂⟩ := adelicTraceReduction hd B N h H hg he (S.trace d) V hV f hu
      (X V hV f hf) (hw V hV f hf) (.inl (hi V hV f hf))
    exact (h₁.trans h₂).symm.trans (hx V hV f hf)
  have hstable : S.IsStableSemiFinite A N b := by
    refine ⟨hb, fun V hV => ?_⟩
    rw [show S.trace b = SI from ht]
    exact hs V hV
  refine ⟨hstable, ht, fun V hV => ⟨hs V hV, (hp V hV).1, ?_, ?_⟩⟩
  · intro rows hr hrp hin
    exact (adelicStableProjection S A N b V hV).2.2.1 rows hr hrp hin hstable
  · intro f hf
    have hsum := hm.hasSum hV hf
    refine ⟨hsum, ?_, (hp V hV).2 f hf⟩
    intro g hg
    exact hsum.congr_fun fun ν => tsum_congr fun c => hg.atHeight_zero ν c

end Langlands.Stabilization.Spectral
