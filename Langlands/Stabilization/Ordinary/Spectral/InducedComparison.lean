import Langlands.Stabilization.Ordinary.Spectral.DiscreteLevel
import Langlands.Stabilization.Ordinary.Spectral.InducedRows
import Langlands.Stabilization.Ordinary.Spectral.OutsideComparison

/-! Distribution comparison between unitary and discrete contributions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open MeasureTheory Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.Stabilization.Vanishing
open scoped Classical NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.InvariantInduction

open DiscreteInduction

universe a b c z v w r k p o u n m l s e

variable {F : Type} [Field F] [NumberField F]

namespace Site.OutsideRows

variable {X : Site.{a,b,c} F} {D : LeviIntegrals.{0,v,w,r} X.Proper}
    (Z : X.OutsideRows.{w,r,k,p,v,a,b,c} D.data)

/-- Choose the self class in each Levi and identify the Weyl ratios
on transporting these Levis to the quasisplit source. -/
structure Principal {M : Type m} (q : M → ℂ) where
  labels : M ≃ D.data.Star
  ratio : ∀ j, D.data.ratio (labels j) = q j
  datum : ∀ R, D.data.Datum R
  self : ∀ R, IsSelf (Z.setting R) (Z.datum R (datum R)).toEell
  unit : ∀ R, D.data.weight R (datum R) = 1

namespace Principal

variable {Z} {M : Type m} {q : M → ℂ} (P : Z.Principal (D := D) q)

theorem unique (R : D.data.Star) (d : D.data.Datum R)
    (hd : IsSelf (Z.setting R) (Z.datum R d).toEell) : d = P.datum R := by
  apply (Z.datum R).injective
  apply Setting.EellOutside.toEell_injective
  obtain ⟨_, _, h⟩ := hd
  obtain ⟨_, _, hp⟩ := P.self R
  exact h.trans hp.symm

def value (R : D.data.Star) (x : D.data.Index R (P.datum R)) : ℂ :=
  D.data.coeff R (P.datum R) x * (Z.row R (P.datum R)).correction x

def integral (j : M) : ℂ :=
  ∫ x, P.value (P.labels j) x ∂D.μ (P.labels j) (P.datum (P.labels j))

theorem total :
    D.total Z.correspondence.S = ∑ᶠ j, q j * P.integral j := by
  unfold LeviIntegrals.total
  rw [← finsum_comp_equiv P.labels]
  refine finsum_congr fun j => ?_
  rw [P.ratio j, finsum_eq_single _ (P.datum (P.labels j))]
  · rw [P.unit, one_mul]
    rfl
  · intro d hd
    have hn : ¬ IsSelf (Z.setting (P.labels j)) (Z.datum (P.labels j) d).toEell :=
      fun h => hd (P.unique _ d h)
    simp [correspondence, OutsideRow.correction, hn]

end Principal
end Site.OutsideRows

namespace Diagram

variable {ι : Type z} {A : Diagram.{a,b,c,z} F ι} {i : ι} {t : ℝ≥0} {f : (A.site i).Test}
    {D : LeviIntegrals.{0,v,w,r} (A.site i).Proper}
    {M : Type m} {q : M → ℂ} {Y : M → InducedRows.{w,r,o,u,n} F}

structure InducedComparison (D : LeviIntegrals.{0,v,w,r} (A.site i).Proper)
    (q : M → ℂ) (Y : M → InducedRows.{w,r,o,u,n} F) where
  star : (A.site i).OutsideRows.{w,r,k,p,v,a,b,c} D.data
  identity : ∀ R, ComesFrom (A.site i).S.twist (star.map R) → ∀ d, (star.row R d).Identity
  weyl : D.Weyl.{0,0,v,w,r,m,l} star.correspondence q (fun j => (Y j).rows)
  estimate : ∀ j, (Y j).base.Estimate
  principal : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → star.Principal (D := D) q

namespace InducedComparison

variable (T : InducedComparison.{a,b,c,z,v,w,r,k,p,o,u,n,m,l} D q Y)

theorem integrable (H : D.Absolute) (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (R : D.data.Star) :
    Integrable ((T.principal hq).value R) (D.μ R ((T.principal hq).datum R)) := by
  have hi := T.weyl.integrable T.star.vanishing (fun j => InducedRows.absolute (T.estimate j))
  exact D.absolute_stable _ H (T.star.formula T.identity) hi hq R ((T.principal hq).datum R)

/-- Compute the proper part before making any comparison with the
ordinary spherical terms. -/
theorem proper {B : A.Series} (H : B.LowerExpansion.{a,b,c,z,v,w,r,s} i t f D)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s})
    (hC : LeviCorrespondenceStatement.{0,0,v,w,0,m,l}) :
    B.proper i t f = (∑ᶠ j, q j * (Y j).term) -
      if (A.site i).S.G.toMultipleGroup.IsQuasiSplit then D.total T.star.correspondence.S
      else 0 := by
  rw [B.proper_integral i t f H.rows H.lower H.test H.matching D H.absolute hL H.term
    H.pairs H.expansion, T.weyl.comparison hC H.absolute (T.star.formula T.identity)
      T.star.vanishing (fun j => InducedRows.absolute (T.estimate j))]
  exact congrArg (· - _) (finsum_congr fun j =>
    congrArg (q j * ·) (InducedRows.inversion (T.estimate j)))

theorem distributions (U : A.Tuples) (h : A.Estimates)
    (H : ((A.unitarySeries U).difference (A.discreteSeries h)).LowerExpansion.{a,b,c,z,v,w,r,s}
      i t f D)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s})
    (hC : LeviCorrespondenceStatement.{0,0,v,w,0,m,l})
    (htr : (U i t).TraceAt f)
    (ho : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → (U i t).Inducing f q Y) :
    ((A.unitarySeries U).endoscopic i t f - (A.discreteSeries h).endoscopic i t f =
      ∑ᶠ j, q j * (Y j).term) ∧
    (∀ hq, (A.unitarySeries U).stable i hq t f - (A.discreteSeries h).stable i hq t f =
      ∑ᶠ j, q j * (T.principal hq).integral j) := by
  have he := (A.induced_iff U h i t f htr _ _).2
    ⟨T.proper H hL hC, fun hq => (ho hq).induced T.estimate⟩
  exact ⟨he.1, fun hq => (he.2 hq).trans (T.principal hq).total⟩

theorem adelic {κ : Type e} {B : DiscreteInduction.Diagram.{a,e} F κ}
    {P : A.Placement B} (compat : P.Compatible) (lower : P.Lower)
    (U : A.Tuples) (h : A.Estimates)
    (H : ((A.unitarySeries U).difference (A.discreteSeries h)).LowerExpansion.{a,b,c,z,v,w,r,s}
      i t f D)
    (hL : LeviExtensionSumStatement.{0,v,w,0,s})
    (hC : LeviCorrespondenceStatement.{0,0,v,w,0,m,l})
    (htr : (U i t).TraceAt f)
    (ho : (A.site i).S.G.toMultipleGroup.IsQuasiSplit → (U i t).Inducing f q Y) :
    ((A.unitarySeries U).endoscopic i t f - B.endoscopic (P.vertex i) t ((P.atSite i).lift f) =
      ∑ᶠ j, q j * (Y j).term) ∧
    (∀ hq, (A.unitarySeries U).stable i hq t f -
      B.stable (P.vertex i) (by rw [← (P.atSite i).setting]; exact hq) t ((P.atSite i).lift f) =
      ∑ᶠ j, q j * (T.principal hq).integral j) := by
  have he := (Placement.induced_iff compat lower U h i t f htr _ _).2
    ⟨T.proper H hL hC, fun hq => (ho hq).induced T.estimate⟩
  exact ⟨he.1, fun hq => (he.2 hq).trans (T.principal hq).total⟩

end InducedComparison
end Diagram
end Langlands.Stabilization.Ordinary.Spectral.InvariantInduction
