import Langlands.Endoscopy.TwistedAubert.GradeLimit

/-! # From orbital charts to the compact intertwining identity -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear HarmonicAnalysis NormalizedIntertwining MeasureTheory TwistedGL
open scoped Classical

universe u v w
variable {n r p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
local notation "𝕋" => E.canonicalTopologicalData
local notation "G" => GeneralLinear n E.Carrier
local instance chartTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance chartTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n
set_option maxHeartbeats 430000

namespace CompactVariation
variable {B C : BlockShape n} {π : Blocks.{u,max u v} E.canonicalTopologicalData B}
  {τ : Blocks.{u,max u v} E.canonicalTopologicalData C} {s t : Fin B.length → ℂ}

/-- Flat extension respects the action of the maximal compact subgroup. -/
theorem extend_compact (f : induced 𝕋 B π s) (g : G) (hg : g ∈ maximalCompact 𝕋 n) :
    extendParameterEquiv π s t ((induced 𝕋 B π s).representation g f) =
      (induced 𝕋 B π t).representation g (extendParameterEquiv π s t f) := by
  apply compactRestriction_injective t
  rw [compactRestriction_extendParameterEquiv]
  funext k
  let kg : maximalCompact 𝕋 n := ⟨k.val * g,Subgroup.mul_mem _ k.prop hg⟩
  exact congrFun (compactRestriction_extendParameterEquiv s t f).symm kg

theorem fixedMap_compact {t' : Fin C.length → ℂ} (A : InducedMap 𝕋 B π s τ t')
    (f : induced 𝕋 B π 0) (g : G) (hg : g ∈ maximalCompact 𝕋 n) :
    fixedMap A ((induced 𝕋 B π 0).representation g f) =
      (induced 𝕋 C τ 0).representation g (fixedMap A f) := by
  change extendParameterEquiv τ t' 0 (A (extendParameterEquiv π 0 s _)) = _
  rw [extend_compact f g hg,A.isIntertwining _ _ g,extend_compact _ g hg]
  rfl
end CompactVariation

namespace GLComplex.Columns
open CompactVariation Aubert.ActualCutComplex
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} {s : Cuts n}
  {L : Y.Columns} {O : SupportOrder E.canonicalTopologicalData L.shape (Aubert.ActualCutComplex.shape s)}
  {i : Fin O.length} {x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)}
  {K : Type w} [Field K] [Algebra K E.Carrier] (c : E.Carrier ≃ₐ[K] E.Carrier)
  (hc : c * c = 1) (hcont : Continuous c)
local notation "C" => Aubert.ActualCutComplex.shape s

namespace RowIntegralChart
variable [MeasurableSpace E.Carrier] {μ : Measure E.Carrier} (J : L.RowIntegralChart O i x μ)
  {z : ℂ} (A : InducedMap E.canonicalTopologicalData L.shape L.blocks (z • x.direction)
    (permutedBlocks x.order L.blocks) (permutedParameter x.order (z • x.direction)))

theorem transfer_compact (a : Y.A) (g : G) (hg : g ∈ maximalCompact 𝕋 n) :
    J.valueAtOne A (action 𝕋 Y.A g a) = gradeAt (L.support O) i g (J.transfer A a) := by
  have ht : J.transfer A (action 𝕋 Y.A g a) = (piece (L.support O) i).ρ g (J.transfer A a) := by
    change J.chart.symm (fixedMap A (L.zeroChart (action 𝕋 Y.A g a))) = _
    have he := L.zeroChart.toIntertwiningMap.isIntertwining _ _ g a
    change L.zeroChart (action 𝕋 Y.A g a) = _ at he
    rw [he,fixedMap_compact A _ g hg]
    exact J.chart.symm.toIntertwiningMap.isIntertwining _ _ g _
  change gradeAt (L.support O) i 1 (J.transfer A (action 𝕋 Y.A g a)) = _
  rw [ht]
  change (J.transfer A a).val.val (1 * g) = (J.transfer A a).val.val g
  rw [one_mul]

omit [MeasurableSpace E.Carrier] in
private theorem piece_ext (f f' : piece (L.support O) i)
    (he : ∀ g ∈ maximalCompact 𝕋 n, gradeAt (L.support O) i g f = gradeAt (L.support O) i g f') :
    f = f' := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨q,hq,k,hk,rfl⟩ := exists_parabolic_mul_maximalCompact 𝕋 C g
  let b : (C).parabolic E.Carrier := ⟨q,hq⟩
  exact (f.val.property b k).trans ((congrArg _ (he k hk)).trans (f'.val.property b k).symm)

include hcont in
theorem transfer_fixed (hp : Y.θ.toMulEquiv = glTwist c n hc) {hs : reflect s = s}
    (Q : QuotientDomains (L.support O) (Y.stableValue hs)) (hi : Q.partner i = i)
    (he : ∀ a, Q.flag.fixedAction ⟨i,hi⟩ (J.valueAtOne A a) = J.valueAtOne A (Y.T a))
    (a : Y.A) : J.transfer A (Y.T a) = (paired Q).fixedAction ⟨i,hi⟩ (J.transfer A a) := by
  apply piece_ext
  intro g hg
  have hm : Y.θ.symm g ∈ maximalCompact 𝕋 n := by
    have h : Y.θ.symm g = glTwist c n hc g := by
      apply Y.θ.injective
      rw [Y.θ.apply_symm_apply]
      change g = Y.θ.toMulEquiv _
      rw [hp,glTwist_glTwist]
    rw [h]
    exact glTwist_mem_maximalCompact E c hc hcont hg
  have heq : Y.T (action 𝕋 Y.A (Y.θ.symm g) a) = action 𝕋 Y.A g (Y.T a) := by
    rw [Y.ht,Y.θ.apply_symm_apply]
  symm
  refine (gradeAt_fixed Q ⟨i,hi⟩ (J.transfer A a) g).trans ?_
  refine (congrArg (Q.flag.fixedAction ⟨i,hi⟩) (J.transfer_compact A a _ hm).symm).trans ?_
  exact (he _).trans ((congrArg (J.valueAtOne A) heq).trans (J.transfer_compact A (Y.T a) g hg))

include hcont in
theorem fixed_identity (hp : Y.θ.toMulEquiv = glTwist c n hc) {hs : reflect s = s}
    (Q : QuotientDomains (L.support O) (Y.stableValue hs)) (hi : Q.partner i = i)
    (he : ∀ a, Q.flag.fixedAction ⟨i,hi⟩ (J.valueAtOne A a) = J.valueAtOne A (Y.T a))
    (f : NormalizedIntertwining.induced 𝕋 L.shape L.blocks 0) :
    fixedMap A (L.zeroChart.toLinearEquiv.conj Y.T.toLinearMap f) =
      J.chart.toLinearEquiv.conj ((paired Q).fixedAction ⟨i,hi⟩) (fixedMap A f) := by
  apply J.chart.toLinearEquiv.symm.injective
  change J.transfer A (Y.T (L.zeroChart.symm f)) = _
  refine (J.transfer_fixed c hc hcont A hp Q hi he (L.zeroChart.symm f)).trans ?_
  refine Eq.trans ?_ (J.chart.toLinearEquiv.symm_apply_apply
    ((paired Q).fixedAction ⟨i,hi⟩ (J.chart.symm (fixedMap A f)))).symm
  exact congrArg ((paired Q).fixedAction ⟨i,hi⟩) (congrArg J.chart.symm
    (congrArg (fixedMap A) (L.zeroChart.toLinearEquiv.apply_symm_apply f)))
end RowIntegralChart

variable {ψ : UnitaryAdditiveCharacter E.Carrier}
  (ν : LocalFactor.PadicAbelian.SelfDualHaar E.canonicalTopologicalData ψ)
  (L : Y.Columns) {P : PairSizes n r} {σ : Equiv.Perm (Fin L.shape.length)}
  (pairs : ColumnOrbits L.shape σ P)

/-- Orbital charts for the support grades indexed by whole cells. -/
def HasRowCharts : Prop :=
  letI : MeasurableSpace E.Carrier := borel _
  ∀ (s : Cuts n) (O : SupportOrder 𝕋 L.shape (Aubert.ActualCutComplex.shape s)) (i : Fin O.length)
    (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)),
    x.cell.val = O.index i → Nonempty (L.RowIntegralChart O i x ν.val.measure)

include hcont in
private theorem chart_integral (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (hk : L.HasCoarseKernel pairs) (hs : reflect s = s) (O : SupportOrder 𝕋 L.shape C)
    (i : Fin O.length) (x : RowAssignment L.shape C) (he : x.cell.val = O.index i)
    (hx : ∀ j, x.val (σ j) = (x.val j).rev) (Q : QuotientDomains (L.support O) (Y.stableValue hs))
    (hi : Q.partner i = i) (hj : letI : MeasurableSpace E.Carrier := borel _
      Nonempty (L.RowIntegralChart O i x ν.val.measure)) :
    ∃ e : (piece (L.support O) i).ρ.Equiv
        (NormalizedIntertwining.induced 𝕋 (permutedShape L.shape x.order)
          (permutedBlocks x.order L.blocks) 0).representation,
      IntegralComparison.{u,v} ν L.blocks x.order x.direction
        (L.zeroChart.toLinearEquiv.conj Y.T.toLinearMap)
        (e.toLinearEquiv.conj ((paired Q).fixedAction ⟨i,hi⟩)) := by
  let : MeasurableSpace E.Carrier := borel _
  let : BorelSpace E.Carrier := ⟨rfl⟩
  obtain ⟨J⟩ := hj
  refine ⟨J.chart,?_⟩
  intro z A hA f
  refine RowIntegralChart.fixed_identity c hc hcont J (z := z) A hp Q hi ?_ f
  intro a
  obtain ⟨y,hy,h₁,h₂⟩ := flat_truncations c hc hcont L pairs hn hp hk hs O i x he hx z a
  exact J.valueAtOne_fixed A Q hi hA a y hy h₁ h₂

include hcont in
/-- The orbital formula and coarse kernel suffice for all sorted integral comparisons. -/
theorem sortedIntegrals_of_charts (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (hk : L.HasCoarseKernel pairs) (hj : HasRowCharts ν L) : SortedIntegrals ν L pairs := by
  intro s hs O H i x he hx
  exact chart_integral c hc hcont ν L pairs hn hp hk hs O i.val x he hx H.domains i.property
    (hj s O i.val x he)

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
