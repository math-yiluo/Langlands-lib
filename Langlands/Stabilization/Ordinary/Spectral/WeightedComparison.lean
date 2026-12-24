import Langlands.Stabilization.Ordinary.Spectral.LeviVanishing
import Langlands.Stabilization.Ordinary.Spectral.OrbitRows

/-! Comparison of the proper Levi integrals in the two spectral expansions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.Stabilization.Geometric Langlands.Stabilization.Vanishing
open scoped Classical NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Diagram

universe a b c z v w r p u k m s l

variable {F : Type} [Field F] [NumberField F] {ι : Type z} {A : Diagram.{a,b,c,z} F ι}

namespace Series

/-- Expansion at each transferred test, together with the classes of
marked Levi pairs used to collect the lower terms. -/
structure LowerExpansion (B : A.Series) (i : ι) (t : ℝ≥0) (f : (A.site i).Test)
    (D : LeviIntegrals.{0,v,w,r} (A.site i).Proper) where
  rows : ∀ e, (A.link i e).Rows
  lower : B.LowerNull i t
  test : ∀ e, (A.site (A.next i e)).Test
  matching : ∀ e, (A.link i e).Matches f (test e)
  absolute : D.Absolute
  term : ∀ e, D.data.Prime e → ℂ
  pairs : Nonempty (D.integrated.PairClasses.{0,v,w,0,s} (A.site i).weight term)
  expansion : ∀ e, B.stable (A.next i e) (A.link i e).target_quasi (t + (A.link i e).shift)
    (test e) = ∑ᶠ j, D.data.primeRatio e j * term e j

end Series

variable {i : ι} {t : ℝ≥0} {f : (A.site i).Test}
    {D : LeviIntegrals.{0,v,w,r} (A.site i).Proper}
    {M : Type m} {q : M → ℂ} {Y : M → OrbitRows.{w,r,p,u,k} F}
    {V : ∀ j, (Y j).rows.Values}

/-- Row estimates and Weyl transport for the inner Levi terms. The stable
correction uses a direct identification only for a quasisplit source. -/
structure Comparison (D : LeviIntegrals.{0,v,w,r} (A.site i).Proper) (f : (A.site i).Test)
    (q : M → ℂ) (Y : M → OrbitRows.{w,r,p,u,k} F) (V : ∀ j, (Y j).rows.Values) where
  star : (A.site i).StarLevis D.data
  weyl : D.Weyl.{0,0,v,w,r,m,l} (star.correspondence f) q (fun j => (Y j).rows)
  estimate : ∀ j, (Y j).Estimate
  alignment : (A.site i).S.G.toMultipleGroup.IsQuasiSplit →
    D.Alignment (star.correspondence f) q (fun j => (Y j).rows) V

namespace Comparison

variable (T : Comparison.{a,b,c,z,v,w,r,p,u,k,m,l} D f q Y V)

theorem absolute (H : D.Absolute) (h : (T.star.correspondence f).VanishingInput) :
    (∀ j, Integrable (fun π => (Y j).coefficient π * (Y j).value π) (Y j).measure) ∧
    ((A.site i).S.G.toMultipleGroup.IsQuasiSplit → ∀ j, (Y j).rows.Absolute (V j)) := by
  refine ⟨fun j => (T.estimate j).integrable, fun hq => ?_⟩
  have hi := T.weyl.integrable h (fun j => (T.estimate j).absolute)
  exact (T.alignment hq).integrable (D.absolute_stable _ H (T.star.formula f) hi hq)

/-- The proper sum is the difference of the two proposed expansions,
with the correction switched off in the nonquasisplit case. -/
theorem proper {B : A.Series} (H : B.LowerExpansion.{a,b,c,z,v,w,r,s} i t f D)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s})
    (hC : LeviCorrespondenceStatement.{0,0,v,w,0,m,l})
    (h : (T.star.correspondence f).VanishingInput) :
    B.proper i t f = (∑ᶠ j, q j * (Y j).term) -
      if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then
        ∑ᶠ j, q j * (Y j).rows.evaluate (V j) else 0 := by
  rw [B.proper_integral i t f H.rows H.lower H.test H.matching D H.absolute hL H.term
    H.pairs H.expansion, T.weyl.comparison hC H.absolute (T.star.formula f) h
      (fun j => (T.estimate j).absolute)]
  refine congrArg₂ (· - ·) (finsum_congr fun j => congrArg (q j * ·) (T.estimate j).inversion) ?_
  split
  · rename_i hq
    exact (T.alignment hq).total
  · rfl

/-- Realize the missing Levi contributions as marked spectral forms. -/
def Missing : Prop :=
  ∀ R, ∀ hm : ¬ ComesFrom (A.site i).S.twist (T.star.map R), ∀ d,
    ∃ Z : T.star.Realization R d, Z.Matches f ∧
      Z.GlobalInput (fun hq => hm (T.star.quasi hq R)) hm

theorem weighted (U : A.Tuples)
    (H : (A.invariantSeries.difference (A.unitarySeries U)).LowerExpansion.{a,b,c,z,v,w,r,s}
      i t f D)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s})
    (hC : LeviCorrespondenceStatement.{0,0,v,w,0,m,l})
    (h : T.Missing)
    (ho : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → (U i t).Identification f q Y) :
    (A.endoscopic i (some t) f - (A.unitarySeries U).endoscopic i t f =
      ∑ᶠ j, q j * (Y j).term) ∧
    (∀ hq, A.stable i hq (some t) f - (A.unitarySeries U).stable i hq t f =
      ∑ᶠ j, q j * (Y j).rows.evaluate (V j)) := by
  exact (A.weighted_iff U i t f _ _).2
    ⟨T.proper H hL hC (T.star.vanishing f h), fun hq => (ho hq).weighted⟩

end Comparison
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction.Diagram
