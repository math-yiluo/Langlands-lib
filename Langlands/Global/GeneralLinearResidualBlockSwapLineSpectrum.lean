import Langlands.Global.GeneralLinearResidualBlockSwapSchemeHecke
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-! # The two-block line as a sum of cuspidal spectral systems -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Global.GeneralLinearResidual

open NumberField Langlands.Automorphic Langlands.Unramified
open Langlands.Automorphic.DiscreteHeckeIsolation CuspidalPairEisenstein
open Langlands.GeneralLinear Langlands.RankinSelberg Langlands.GodementJacquet.TwoBlock

variable {F : Type} [Field F] [NumberField F] {r t : ℕ}

theorem blockSwapLinePhase_eq (r t : ℕ) (v : FinitePlace F) (z : ℂ) (i : Fin 2) :
    twoBlockLinePhase r t (blockSwapLocalCardinality v) z i =
      (HeckeCharacter.normPower F (blockSwapLineExponent r t z i)).finiteUniformizerValue v := by
  have hq : (CuspidalPairFunctionalEquation.residueCardinality v : ℂ) ≠ 0 := by
    have := CuspidalPairEulerConvergence.two_le_residueCardinality v
    exact_mod_cast (show CuspidalPairFunctionalEquation.residueCardinality v ≠ 0 by omega)
  have he : blockSwapLineExponent r t z i = z * twoBlockDirection r t i := by
    by_cases h : i = 0 <;> simp [blockSwapLineExponent, twoBlockDirection, h]
  apply Units.ext
  rw [NormPowerTwist.finiteUniformizerValue_normPower, Complex.cpow_def_of_ne_zero hq,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _), he, mul_neg, ← neg_mul]
  rfl

private theorem tupleMultiset {n : ℕ} (a : Fin n → ℂˣ) :
    (Eigenvalues.ofTuple a : Multiset ℂˣ) = ∑ i, ({a i} : Multiset ℂˣ) := by
  change (List.ofFn a : Multiset ℂˣ) = _
  rw [← Fin.univ_val_map, Finset.sum_eq_multiset_sum]
  simpa only [Multiset.map_map, Function.comp_def] using
    (Multiset.sum_map_singleton (Finset.univ.val.map a)).symm

theorem twoBlockLineEigenvalues_sum (r t : ℕ)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ) (z : ℂ) :
    (twoBlockLineEigenvalues r t a q z : Multiset ℂˣ) =
      ∑ i, (Eigenvalues.scale (twoBlockLinePhase r t q z i)
        (Eigenvalues.ofTuple (twoBlockBaseTuple r t a i)) : Multiset ℂˣ) := by
  let B := succBlockShape (twoBlockDegrees r t) (twoBlockDegrees_sum r t)
  let u := twoBlockLineTuple r t a q z
  rw [← ofTuple_twoBlockLineTuple, tupleMultiset]
  calc
    _ = ∑ x : B.Index, ({u (B.indexEquiv x)} : Multiset ℂˣ) :=
      (Fintype.sum_equiv B.indexEquiv _ _ fun _ => rfl).symm
    _ = ∑ i, ∑ j, ({u (B.index i j)} : Multiset ℂˣ) :=
      Fintype.sum_sigma fun x : B.Index => ({u (B.indexEquiv x)} : Multiset ℂˣ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← twoBlockLineTuple_block, tupleMultiset]

variable [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
  {T' : CuspidalOperatorRealization F t} (P : CuspidalSpectralPresentation.{0,0} T)
  (Q : CuspidalSpectralPresentation.{0,0} (dualRealization T')) (z : ℂ)

/-- The presented spectra of the two cuspidal classes on the centred line. -/
def blockSwapLineSpectralSystem (P : CuspidalSpectralPresentation.{0,0} T)
    (Q : CuspidalSpectralPresentation.{0,0} (dualRealization T')) (z : ℂ) (i : Fin 2) :
    SpectralSystem (FinitePlace F) (blockSwapLineClass T T' z i).rank :=
  Fin.cases (motive := fun j => SpectralSystem (FinitePlace F) (blockSwapLineClass T T' z j).rank)
    (P.heckeDeterminantTwist (HeckeCharacter.normPower F (blockSwapLineExponent r t z 0))).spectralSystem
    (Fin.cases (motive := fun j : Fin 1 =>
      SpectralSystem (FinitePlace F) (blockSwapLineClass T T' z j.succ).rank)
      (Q.heckeDeterminantTwist (HeckeCharacter.normPower F (blockSwapLineExponent r t z 1))).spectralSystem
      (fun j => Fin.elim0 j)) i

theorem blockSwapLineClass_hasSpectralSystem (i : Fin 2) :
    PositiveRankCuspidalClass.HasSpectralSystem.{0,0} (blockSwapLineClass T T' z i)
      (blockSwapLineSpectralSystem P Q z i) := by
  fin_cases i
  · exact ⟨_, P.heckeDeterminantTwist (HeckeCharacter.normPower F (blockSwapLineExponent r t z 0)), rfl, rfl⟩
  · exact ⟨_, Q.heckeDeterminantTwist (HeckeCharacter.normPower F (blockSwapLineExponent r t z 1)), rfl, rfl⟩

theorem blockSwapLineSpectralSystem_sum (v : FinitePlace F) (hP : v ∉ P.exceptional)
    (hQ : v ∉ Q.exceptional) (hv : ∀ i, v ∉ (blockSwapLineSpectralSystem P Q z i).exceptional) :
    (twoBlockLineEigenvalues r t (blockSwapLocalSpectrumTuple r t
      (P.spectralSystem.eigenvalues v hP) (Q.spectralSystem.eigenvalues v hQ))
      (blockSwapLocalCardinality v) z : Multiset ℂˣ) =
      ∑ i, ((blockSwapLineSpectralSystem P Q z i).eigenvalues v (hv i) : Multiset ℂˣ) := by
  have hs := blockSwapLocalSpectrumTuple_spec r t (P.spectralSystem.eigenvalues v hP)
    (Q.spectralSystem.eigenvalues v hQ)
  rw [twoBlockLineEigenvalues_sum, Fin.sum_univ_two, Fin.sum_univ_two,
    hs.1, hs.2, blockSwapLinePhase_eq, blockSwapLinePhase_eq]
  rfl

/-- Agreement of the ambient Satake multisets almost everywhere identifies
all the cuspidal classes, including ranks and multiplicities. -/
theorem classes_eq_blockSwapLineClass_of_eventually {k : ℕ} {n : Fin k → ℕ}
    {U : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (U i))
    (he : ∀ᶠ v in Filter.cofinite, ∀ (hP : v ∉ P.exceptional) (hQ : v ∉ Q.exceptional)
      (hv : v ∉ (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional),
      (twoBlockLineEigenvalues r t (blockSwapLocalSpectrumTuple r t
        (P.spectralSystem.eigenvalues v hP) (Q.spectralSystem.eigenvalues v hQ))
        (blockSwapLocalCardinality v) z : Multiset ℂˣ) =
        ∑ i, ((R i).spectralSystem.eigenvalues v
          (SpectralSystem.not_mem_exceptional (fun l => (R l).spectralSystem) v hv i) : Multiset ℂˣ)) :
    Finset.univ.val.map (fun i => (⟨n i, (U i).isoClass⟩ : PositiveRankCuspidalClass F)) =
      Finset.univ.val.map (blockSwapLineClass T T' z) := by
  classical
  let c (i : Fin k) : PositiveRankCuspidalClass F := ⟨n i, (U i).isoClass⟩
  let s (i : Fin k) : SpectralSystem (FinitePlace F) (c i).rank := (R i).spectralSystem
  let b := blockSwapLineSpectralSystem P Q z
  have hc : ∀ i, PositiveRankCuspidalClass.HasSpectralSystem.{0,0} (c i) (s i) :=
    fun i => ⟨U i, R i, rfl, rfl⟩
  have hs : (SpectralSystem.finiteSum s).SameEulerPolynomials (SpectralSystem.finiteSum b) := by
    filter_upwards [he, P.exceptional.eventually_cofinite_notMem,
      Q.exceptional.eventually_cofinite_notMem] with v hv hP hQ
    intro hvs hvb
    have heq := (hv hP hQ hvs).symm.trans
      (blockSwapLineSpectralSystem_sum P Q z v hP hQ (SpectralSystem.not_mem_exceptional b v hvb))
    exact congrArg (fun m : Multiset ℂˣ =>
      (m.map (fun w : ℂˣ => 1 - Polynomial.C (w : ℂ) * Polynomial.X)).prod) heq
  obtain ⟨e, heq⟩ := Automorphic.Unramified.cuspidalSpectralRigidity.{0,0}.2.2 F k 2 c
    (blockSwapLineClass T T' z) s b hc (blockSwapLineClass_hasSpectralSystem P Q z) hs
  change Finset.univ.val.map c = _
  have h : c = blockSwapLineClass T T' z ∘ e := funext heq
  rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

end Langlands.Global.GeneralLinearResidual
