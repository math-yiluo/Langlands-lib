import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCoordinateLines
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCorrelation
import Langlands.Covering.KazhdanPatterson.KPJointSplitPeriod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 280000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped CompactlySupported ComplexConjugate
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula KPTraceCoverData
open Langlands.Global.GeneralLinearGroupPoints

variable (F : Type) [Field F] [NumberField F] {W : Type}
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π" => leftQuotientMap Λ
local notation "D" => rationalDiagonal F
local notation "P" => splitPeriodization F
local notation "Letters" => List (W × Fin 3 × Bool)
variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]

/-- Normalized period at the identity for a family of diagonal tests. -/
def splitWordPeriod (q : W → ℕ) (k : Letters → C_c(↥Z, ℂ)) (l : List (W × ℕ × ℤ)) : ℂ :=
  tameScale q l * P (k (tameLetters l)) (π 1)

variable {q : W → ℕ} {x y : W → ↥(ordinaryDiagonal F)} {f : List (W × Fin 3 × Bool) → C_c(↥(ordinaryDiagonal F), ℂ)}

theorem SplitTranslationAction.periodize
    (h : SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => f l z)) :
    SplitTranslationAction (fun a => ⇑(rightTranslate Λ a)) q x y (fun l => ⇑(P (f l))) := by
  constructor
  · intro w l z
    induction z using Quotient.inductionOn with
    | h t =>
      change (Real.sqrt (q w) : ℂ)⁻¹ * P (f ((w,1,false) :: l)) (π t) = P (f l) (π (t*x w)) + P (f l) (π (t*y w))
      simp only [splitPeriodization_mk]
      rw [← Summable.tsum_add (summable_of_hasFiniteSupport (finite_rationalDiagonal_support F (f l) (t*x w)))
        (summable_of_hasFiniteSupport (finite_rationalDiagonal_support F (f l) (t*y w))),← tsum_mul_left]
      refine tsum_congr fun s => ?_
      rw [h.trace,mul_assoc,mul_assoc]
  · intro w l z
    induction z using Quotient.inductionOn with
    | h t =>
      change P (f ((w,2,false) :: l)) (π t) = P (f l) (π (t*(x w*y w)))
      simp only [splitPeriodization_mk]
      refine tsum_congr fun s => ?_
      rw [h.det,mul_assoc]
  · intro w l z
    induction z using Quotient.inductionOn with
    | h t =>
      change P (f ((w,2,true) :: l)) (π t) = P (f l) (π (t*(x w*y w)⁻¹))
      simp only [splitPeriodization_mk]
      refine tsum_congr fun s => ?_
      rw [h.invDet,mul_assoc]

private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
private local instance : DiscreteTopology (Λ) := discreteTopology_subgroupOf Δ Z
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace
variable [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
private local instance : SecondCountableTopology (Z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (Z) := inferInstanceAs (BorelSpace {x : N // x ∈ Z})
variable [MeasurableSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  [BorelSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  {μ : Measure (↥(ordinaryDiagonal F))} [IsLocallyFiniteMeasure μ]
  {ν : Measure (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))}

omit [BorelSpace (Q)] in
theorem splitPeriodization_correlation (hν : IsCompatible Λ μ Measure.count ν)
    (u v : C_c(↥Z, ℂ)) : P (splitGroupCorrelation μ u v) (π 1) =
      ∫ z, P u z * conj (P v z) ∂ν := by
  have he (k : C_c(↥Z, ℂ)) (z : Z) : P k (π z) = ∑' a : Λ, k (a.val*z) := by
    rw [splitPeriodization_mk,← (rationalDiagonalEquiv F).tsum_eq]
    rfl
  rw [he]
  simp only [mul_one]
  exact period_splitGroupCorrelation μ Λ hν u v (P u) (P v) (he u) (he v)

/-- It suffices to identify the correlation at the rational diagonal elements. -/
theorem lineTrace_splitWordPeriod (hν : IsCompatible Λ μ Measure.count ν)
    (h : SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => f l z))
    (hx : ∀ w, diagonalDegree F (x w) ≠ 0)
    (hy : ∀ w, diagonalDegree F (y w) = -diagonalDegree F (x w))
    (g : C_c(↥Z, ℂ)) (k : Letters → C_c(↥Z, ℂ))
    (hk : ∀ l s, k (tameLetters l) (D s) = splitGroupCorrelation μ (f (tameLetters l)) g (D s)) :
    LineTrace (splitWordPeriod F q k) := by
  have ht := lineTrace_diagonalCorrelation F hν (h.periodize F) hx hy (P g)
  convert ht using 1
  funext l
  rw [splitWordPeriod,splitQuotientCorrelation,← splitPeriodization_correlation F hν]
  simp only [splitPeriodization_mk,mul_one,hk]

end Langlands.KazhdanPatterson.RankTwoMoments
