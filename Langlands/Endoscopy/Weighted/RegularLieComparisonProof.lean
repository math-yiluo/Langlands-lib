import Langlands.Endoscopy.Weighted.RegularLieComparison
import Langlands.Endoscopy.Weighted.RegularLieTowerProof
import Langlands.Endoscopy.Weighted.RegularChartComparisonProof
import Langlands.Endoscopy.Weighted.RegularLabellingProof
import Langlands.Endoscopy.Weighted.StableTowerTransportProof

/-! # Reduction masses and stable subtraction at a shared label -/

noncomputable section
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w s

namespace RegularLieTower

variable {A : BasedDatum} {Γ : Type w} [Group Γ] [Finite Γ] {r : Γ →* A.datum.Aut} {S : Set A.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
  {b : RegularParameter π r S} {c : RegularParameter π' r S}
  {D : RegularLieTower b} {E : RegularLieTower c}

/-- Any family induced by a reduction Haar measure computes the canonical value at the root. -/
theorem ReductionMeasures.value {m : ∀ i, (D.sums.data i).Measures} (hm : D.ReductionMeasures m) :
    D.reductionValue = LieSumData.stableValue D.sums.tower D.sums.data m D.root := by
  obtain ⟨dt, ht, hi⟩ := hm
  exact ((D.isReductionValue_iff _).mp ⟨dt, ht, _, ⟨m, hi, fun _ => rfl⟩, rfl⟩).symm

/-- Extract measures at all nodes from an evaluation at the canonical scalar. -/
theorem exists_reductionMeasures (D : RegularLieTower b) : ∃ m, D.ReductionMeasures m := by
  obtain ⟨dt, ht, _, ⟨m, hi, _⟩, _⟩ := (D.isReductionValue_iff _).mpr rfl
  exact ⟨m, dt, ht, hi⟩

/-- Off the integral locus, geometric support kills every input to stable subtraction. -/
theorem Supported.zero (hs : D.Supported) (hb : ¬b.Integral) : D.reductionValue = 0 := by
  obtain ⟨m, hm⟩ := D.exists_reductionMeasures
  rw [hm.value, LieSumData.stableValue]
  exact D.sums.tower.stable_zero _ (fun i => LieSumData.value_eq_zero _ _
    (fun a g h => hb (hs i a g h))) _

/-- Transport equality of the ordinary sums through the related towers to their roots. -/
theorem ComparedAtFacet.value_eq {q : ℕ} (h : D.ComparedAtFacet E q) :
    D.reductionValue = E.reductionValue := by
  obtain ⟨m, n, R, hm, hn, hr, ht, hc⟩ := h
  rw [hm.value, hn.value, LieSumData.stableValue, LieSumData.stableValue]
  have he := StableTower.transport D.sums.tower E.sums.tower R (fun _ _ => 1)
    (fun i => (D.sums.data i).value (m i) (fun _ => 1))
    (fun j => (E.sums.data j).value (n j) (fun _ => 1)) ht (by
      intro i j hij
      obtain ⟨_, _, _, _, h⟩ := hc i j hij
      rw [one_mul]
      exact h.trivial_eq) D.root E.root hr
  exact he.trans (one_mul _)

/-- A shared label determines the same reduction mass even for nonintegral parameters. -/
theorem mass_eq {k : Type v} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {P : LabelField π₀ π} {Q : LabelField π₀ π'} (D : RegularLieTower b) (E : RegularLieTower c)
    (hS : IsLevi A r S) (hu : IsUnit (Nat.card A.datum.weylGroup : AlgebraicClosure k))
    (hm : RegularParameter.Matches P Q b c) : reductionMass D.e = reductionMass E.e := by
  obtain ⟨z, hb, hc⟩ := hm
  obtain ⟨_, _, _, _, hd, he, _⟩ := regularChartComparison S r π₀ P.grading π Q.grading π'
    b c z D.X E.X D.e E.e D.hT E.hT tameOperatorStatement tameOperatorStatement
    tameEquivariance tameEquivariance toralAlgorithm toralAlgorithm hS hu P.matches_quotient
    Q.matches_quotient hb hc D.orbit E.orbit D.chart E.chart
  exact hd.trans he.symm

end RegularLieTower

-- Keep the universe parameters in the order of `RegularLieComparisonStatement`.
universe a tF vL wL iL jL kL sL tL x y vF wF iF jF kF sF

/-- Compare masses for all matches, compare stable values on integral matches under
the ordinary comparison, and deduce vanishing from support in each field separately. -/
theorem regularLieComparison {A : BasedDatum.{a,x,y}} {Γ : Type w} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {k : Type v} [Field k] [Finite k]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (D : ∀ b : RegularParameter π r S, RegularLieTower.{u,w,vF,wF,iF,jF,kF,sF,tF,a,x,y} b)
    (E : ∀ c : RegularParameter π' r S, RegularLieTower.{s,w,vL,wL,iL,jL,kL,sL,tL,a,x,y} c) :
    RegularLieComparisonStatement P Q D E := by
  intro hS hu
  have hm (b c) (h : RegularParameter.Matches P Q b c) := (D b).mass_eq (E c) hS hu h
  exact ⟨hm, fun hc b c h hb hc' => (hc b c h hb hc' (hm b c h)).value_eq,
    fun _ hs => hs.zero, fun _ hs => hs.zero⟩

end Langlands.Endoscopy.Weighted
