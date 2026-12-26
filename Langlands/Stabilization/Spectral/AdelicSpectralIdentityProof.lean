import Langlands.Stabilization.Spectral.AdelicSpectralIdentity
import Langlands.Stabilization.Spectral.AdelicPairTraceProof
import Langlands.Stabilization.Spectral.AdelicTraceDeterminationProof
import Langlands.Stabilization.Spectral.AdelicTraceReductionProof

/-! # Recovering the spectral coefficients one infinitesimal character at a time -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {M : AdelicDiscreteModel D} {N : AdelicSpectralNorms D} {d : I → ℂ}

/-- The sum over spherical characters suffices at fixed infinitesimal character. -/
theorem AdelicEndoscopicFamily.UnitTraceIdentity.coefficients_eq
    (hu : B.UnitTraceIdentity M) (hm : M.Realizes K S N d) (h : B.Inputs N) :
    d = B.coefficients := by
  have hd := adelicDiscreteDecomposition B N h
  have ht := adelicTraceDetermination S N d B.coefficients hm.1 hd.1
  funext i
  let ν := S.infinitesimal i
  have he : S.infinitesimalPart d ν = S.infinitesimalPart B.coefficients ν := by
    apply (ht.1 ν).mp
    apply (eventually_ge_atTop ram).mono
    intro V hV f hf
    have e := adelicPairTrace B N h V hV f
    obtain ⟨g, hg⟩ := e.1 hf
    have hd₁ := ((adelicUnitSum S N d hm.1 f).2 V hV hf).2.1 ν
    have hd₂ := ((adelicUnitSum S N B.coefficients hd.1 f).2 V hV hf).2.1 ν
    rw [← hd₁.2.tsum_eq, ← hd₂.2.tsum_eq]
    apply tsum_congr
    intro c
    rw [(hm.2 V hV ν c f).2, hu V hV f hf g hg ν c, (hd.2.2.1 V hV).1 ν c,
      (e.2 g hg ν c).2]
  simpa [AdelicSpectrum.infinitesimalPart, ν] using congrFun he i

theorem adelicSpectralIdentity : AdelicSpectralIdentityStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ _ D K ram I S B M N d hm h he
  have hd := adelicDiscreteDecomposition B N h
  have ha : B.SpectralIdentity d → B.TraceIdentity M := by
    intro hs V hV f _ g hg ν c
    rw [← (hm.2 V hV ν c f).2, hs V hV ν c]
    exact ((adelicPairTrace B N h V hV f).2 g hg ν c).2
  have hb : B.TraceIdentity M → B.UnitTraceIdentity M :=
    fun ht V hV f hf => ht V hV f (Or.inl hf)
  have hc : B.UnitTraceIdentity M → d = B.coefficients := fun hu => hu.coefficients_eq hm h
  have hp : d = B.coefficients → B.SpectralIdentity d := by
    intro eq V hV ν c
    rw [eq, (hd.2.2.1 V hV).1 ν c]
  have hi : B.SpectralIdentity d ↔ d = B.coefficients := ⟨hc ∘ hb ∘ ha, hp⟩
  refine ⟨?_, hi, ⟨hp ∘ hc, hb ∘ ha⟩, ⟨hb, ha ∘ hp ∘ hc⟩, ?_, ?_⟩
  · intro hl V hV f hf
    exact hf.elim (adelicPairTrace B N h V hV f).1 (hl V hV f)
  · intro hpeak
    rw [hi, ← hd.2.1]
    constructor
    · intro ht
      apply ((adelicTraceDetermination S N d B.coefficients hm.1 hd.1).2.2 hpeak).mp
      exact Eventually.of_forall fun _ f _ => congrFun ht f
    · exact congrArg S.trace
  intro htrip H hgeo X hw hs
  have hr (V) (hV) (f) (hf) := adelicTraceReduction htrip B N h H hgeo he (S.trace d)
    V hV f hf (X V hV f hf) (hw V hV f hf) (Or.inr (hs V hV f hf))
  have hdif : (∀ V hV f hf, (X V hV f hf).discreteDifference = 0) ↔
      S.trace d = B.distribution := by
    constructor
    · intro hz
      funext f
      obtain ⟨V, hV, hf⟩ := (adelicUnitSum S N d hm.1 f).1.exists
      exact sub_eq_zero.mp ((hr V hV f hf).2.symm.trans (hz V hV f hf))
    · intro ht V hV f hf
      exact (hr V hV f hf).2.trans (sub_eq_zero.mpr (congrFun ht f))
  refine ⟨Iff.trans ?_ hdif, hdif⟩
  exact ⟨fun hz V hV f hf => (hr V hV f hf).1.symm.trans (hz V hV f hf),
    fun hz V hV f hf => (hr V hV f hf).1.trans (hz V hV f hf)⟩

end Langlands.Stabilization.Spectral
