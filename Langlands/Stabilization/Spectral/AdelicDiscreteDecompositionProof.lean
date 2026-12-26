import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition
import Langlands.Stabilization.Spectral.AdelicTransferRealizationProof
import Langlands.Stabilization.Spectral.AdelicLevelSumProof
import Langlands.Stabilization.Spectral.AdelicTraceDeterminationProof

/-! # Proof of the discrete level and projection formulas -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {N : AdelicSpectralNorms D}

namespace DiscreteSource.Inputs

variable {P : DiscreteSource.{v,w,v',w'} S}

private theorem realize (h : P.Inputs N) : S.IsSemiFinite N P.rows.total ∧
    S.trace P.rows.total = P.tests.transfer P.stable := by
  have t := adelicTransferRealization P.tests P.rows P.norms N P.stable h.induction
    h.bounds h.coherent h.comparison
  exact ⟨t.1, t.2.1⟩

private theorem project (h : P.Inputs N) {V : Finset (FinitePlace F)} (hV : ram ⊆ V) :
    ∀ ν c, S.part P.rows.total V ν c = P.transferredPart V ν c := by
  have t := adelicTransferBounds P.rows P.norms N P.stable h.induction.1 h.bounds h.coherent
  exact fun ν c => funext (t.2.1 V hV ν c)

end DiscreteSource.Inputs

/-- Assemble the transfers before subtracting from the invariant discrete trace. -/
theorem adelicDiscreteDecomposition : AdelicDiscreteDecompositionStatement.{v,w,v',w',u} := by
  intro F _ _ G _ _ _ D K ram I S B N h
  have hs := adelicLevelSum S N B.r B.E B.weight (fun j => (B.source j).rows.total)
    (fun j => (h.each j).realize.1) B.level h.support h.archimedean
  have hb : S.IsSemiFinite N B.coefficients := hs.2.1
  have he (j : B.J) : S.trace (B.source j).rows.total =
      (B.source j).tests.transfer (B.source j).stable := (h.each j).realize.2
  have hv (V) (hV : ram ⊆ V) (j) (hj : j ∈ B.E V) : ram ∪ B.r j ⊆ V :=
    Finset.union_subset hV ((B.level V hV j).mp hj)
  have hp (V) (hV : ram ⊆ V) : ∀ ν c, S.part B.coefficients V ν c = B.atPair V ν c := by
    intro ν c
    refine ((hs.2.2 V hV).1 ν c).trans (Finset.sum_congr rfl ?_)
    intro j hj
    exact congrArg (B.weight j • ·) ((h.each j).project (hv V hV j hj) ν c)
  have hsum (V) (hV : ram ⊆ V) (f : D.Test) (hf : IsUnitOff K.L V f.val) :
      HasSum (fun j => B.weight j * (B.source j).tests.transfer (B.source j).stable f)
        (∑ j ∈ B.E V, B.weight j * (B.source j).tests.transfer (B.source j).stable f) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    rw [← he j, ((hs.2.2 V hV).2 f hf).1 j hj, mul_zero]
  have ht : S.trace B.coefficients = B.distribution := by
    funext f
    obtain ⟨V, hV, hf⟩ := (adelicUnitSum S N _ hb f).1.exists
    refine (((hs.2.2 V hV).2 f hf).2.2).trans ?_
    refine Eq.trans (Finset.sum_congr rfl ?_) (hsum V hV f hf).tsum_eq.symm
    exact fun j _ => congrArg (B.weight j * ·) (congrFun (he j) f)
  refine ⟨hb, ht, fun V hV => ⟨hp V hV, fun f hf => ⟨hsum V hV f hf, ?_⟩⟩, ?_⟩
  · intro j hj
    have hx := adelicTransferTrace (B.source j).tests (B.source j).norms (B.source j).stable
      (h.each j).induction f
    exact ⟨hx.2.1 V ((h.each j).bad.trans (hv V hV j hj)) hf,
      fun g hg => hx.2.2.2 g hg.adelic⟩
  · intro A d disc _ hd hd'
    have ha := S.isSemiFinite_sub hd hb
    have htr : S.trace (B.stableCoefficients A d) = B.stableDiscrete A disc := by
      funext f
      exact (S.trace_sub hd hb f).trans (congrArg₂ (· - ·) (congrFun hd' f) (congrFun ht f))
    refine ⟨ha, htr, fun V hV => ⟨?_, ?_⟩⟩
    · intro ν c
      rw [← hp V hV ν c]
      funext i
      simp only [AdelicEndoscopicFamily.stableCoefficients, AdelicSpectrum.part,
        AdelicSpectrum.infinitesimalPart, Pi.sub_def, Set.indicator_sub]
    · intro f hf
      rw [← htr]
      exact ((adelicUnitSum S N _ ha f).2 V hV hf).2

end Langlands.Stabilization.Spectral
