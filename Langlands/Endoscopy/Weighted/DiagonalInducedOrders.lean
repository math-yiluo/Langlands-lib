import Langlands.Endoscopy.Weighted.InducedDiscriminantChart
import Langlands.Endoscopy.Weighted.DiagonalBranchOrders

/-! # Induced discriminants and their orders on the original branch list -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates MvPolynomial DiagonalPencil LocalField CentralProjection PrincipalOrders
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 15000

universe u v
variable {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {E : RootInduction ρ σ S M}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {r : ℕ} [NeZero r] {B : E.DiagonalModel π r}
    {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
    {R : Node S} (A : InducedDatum ρ R)

/-- The discriminant of the induced system on the original quotient chart. -/
def inducedDiscriminant (hx : J.Sections m x) {R : Node S} (A : InducedDatum ρ R) (s : Bool) : B.twist.P.deckFixed s := by
  let y := fun i => B.twist.P.sectionComponent s (x i)
  let δ := E.endoscopicAction.comp B.twist.d
  refine ⟨aeval y ((A.commonChart E).ambientDiscriminant B.data.T), ?_⟩
  intro ξ
  have h : (B.twist.P.rationalDeck s ξ).toAlgHom.comp (aeval y) =
      (aeval y).comp (action B.data.T δ ξ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, AlgHom.comp_apply, B.data.linear.evaluate]
    change B.twist.P.rationalDeck s ξ (B.twist.P.sectionComponent s (x i)) = _
    rw [← B.twist.P.sectionComponent_deck, hx.compatible, map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  have he := DFunLike.congr_fun h ((A.commonChart E).ambientDiscriminant B.data.T)
  have hd : (A.commonChart E).MatchesAction (A.η.comp B.twist.d) δ :=
    fun g => A.commonChart_matches E (B.twist.d g)
  simp only [AlgHom.comp_apply, hd.ambientDiscriminant] at he
  exact he

theorem inducedDiscriminant_apply (s : Bool) :
    (inducedDiscriminant hx A s).val = aeval (fun i => B.twist.P.sectionComponent s (x i))
      ((A.commonChart E).ambientDiscriminant B.data.T) := rfl

theorem inducedDiscriminant_dvd (s : Bool) :
    inducedDiscriminant hx A s ∣ B.lowerDiscriminant s hx := by
  have h : (inducedDiscriminant hx A s).val ∣ (B.lowerDiscriminant s hx).val :=
    map_dvd (aeval (fun i => B.twist.P.sectionComponent s (x i))) (A.commonChart_dvd E B.data.T)
  by_cases hf : (inducedDiscriminant hx A s).val = 0
  · have hg : B.lowerDiscriminant s hx = 0 := Subtype.ext (zero_dvd_iff.mp (hf ▸ h))
    rw [hg]; exact dvd_zero _
  obtain ⟨z, hz⟩ := h
  have hi (ξ) : B.twist.P.rationalDeck s ξ z = z := by
    have he := (B.lowerDiscriminant s hx).property ξ
    rw [hz, map_mul, (inducedDiscriminant hx A s).property ξ] at he
    exact mul_left_cancel₀ hf he
  exact ⟨⟨z, hi⟩, Subtype.ext hz⟩

theorem inducedDiscriminant_ne_zero (ha : B.lowerDiscriminant true hx ≠ 0) :
    inducedDiscriminant hx A true ≠ 0 := ne_zero_of_dvd_ne_zero ha (inducedDiscriminant_dvd hx A true)

theorem inducedDiscriminant_colength (ha : B.lowerDiscriminant true hx ≠ 0) :
    Module.finrank B.k (B.twist.P.deckFixed true ⧸ Ideal.span {inducedDiscriminant hx A true}) =
      m * B.twist.P.projectionDegree * Nat.card A.H.I := by
  rw [mul_right_comm]
  have hg : B.twist.P.Glues (by decide : true ≠ false) (m * Nat.card A.H.I)
      (inducedDiscriminant hx A true).val (inducedDiscriminant hx A false).val := by
    rw [inducedDiscriminant_apply, inducedDiscriminant_apply]
    exact B.twist.P.glues_aeval (x := x) ((A.commonChart E).ambientDiscriminant_weight B.data.T)
      hx.section_mem
  refine B.twist.P.colength_fixed (x := inducedDiscriminant hx A true)
    (y := inducedDiscriminant hx A false) hg (inducedDiscriminant_ne_zero hx A ha) ?_
  intro q hq h
  exact lowerDiscriminant_unit_on_fibre hx hq (.inr rfl)
    (q.mem_of_dvd (inducedDiscriminant_dvd hx A false) h)

namespace BranchList
variable {hx} {p : ℕ} (T : B.BranchList p hx)

theorem inducedTotalOrder (ha : B.lowerDiscriminant true hx ≠ 0) :
    PrincipalOrders.order (inducedDiscriminant hx A true) (B.twist.P.markedPoint true).basePlace +
      (T.places.map (fun q => B.twist.P.closedDegree true (T.upper q) *
        PrincipalOrders.order (inducedDiscriminant hx A true) q.val)).sum =
      m * B.twist.P.projectionDegree * Nat.card A.H.I := by
  let P := B.twist.P
  let o := (P.markedPoint true).basePlace
  let l := o :: T.places.map Subtype.val
  have : Infinite (P.deckFixed true) := Infinite.of_injective _ (P.injective_fixedProject true)
  have hl : l.Nodup := List.nodup_cons.mpr
    ⟨fun h => ((T.mem_lower o).mp h).2.2 rfl, T.lower_nodup⟩
  have hs (q : Ideal (P.deckFixed true)) (hq : q.IsMaximal) (hd : inducedDiscriminant hx A true ∈ q) :
      q ∈ l := List.mem_cons.mpr (or_iff_not_imp_left.mpr fun h =>
        (T.mem_lower q).mpr ⟨hq, q.mem_of_dvd (inducedDiscriminant_dvd hx A true) hd, h⟩)
  have hf (q : Ideal (P.deckFixed true)) (hq : q ∈ l) : Finite (P.deckFixed true ⧸ q) := by
    rcases List.mem_cons.mp hq with rfl | h
    · exact Finite.of_surjective _ (P.markedBaseEquiv true).surjective
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp h
    rw [T.contracts z]
    exact (P.deckFrob_spec true (T.upper z)).finite_quotient
  have ho : Module.finrank B.k (B.twist.P.deckFixed true ⧸ o) = 1 :=
    (P.markedBaseEquiv true).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self _)
  rw [← inducedDiscriminant_colength hx A ha,
    colength_eq_sum B.k (inducedDiscriminant_ne_zero hx A ha) l hl hs hf]
  simp only [l, List.map_cons, List.sum_cons, ho, one_mul, List.map_map]
  refine congrArg₂ Nat.add rfl ?_
  apply congrArg List.sum
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply]
  rw [T.contracts q]
  rfl

end BranchList

private theorem marked_normalized (s : Bool) :
    NormalizedAt (B.twist.P.markedPoint s).basePlace (AddValuation.comap
      (B.twist.E.embed.comp (B.twist.P.markedPoint s).baseSeries).toRingHom
      (algebraicExtensionAddValuation F (SeparableClosure F))) := by
  let o := B.twist.P.markedPoint s
  refine ⟨fun a => B.twist.E.integral (o.baseSeries a), ?_, B.twist.P.fixedParameter s, ?_⟩
  · intro a ha
    obtain ⟨f, hf⟩ := (o.baseSeries_dvd_iff a 1).mpr (by simpa using ha)
    change 1 ≤ algebraicExtensionAddValuation F (SeparableClosure F) (B.twist.E.embed (o.baseSeries a))
    rw [hf, pow_one, map_mul, AddValuation.map_mul, B.twist.E.parameter, WithTop.coe_one]
    exact le_add_of_nonneg_right (B.twist.E.integral f)
  · change algebraicExtensionAddValuation F (SeparableClosure F)
      (B.twist.E.embed (o.baseSeries (B.twist.P.fixedParameter s))) = 1
    rw [o.baseSeries_parameter, B.twist.E.parameter, WithTop.coe_one]

theorem induced_retained_order (ha : B.lowerDiscriminant true hx ≠ 0)
    {b : RegularParameter π ρ S} (hb : B.Represents x b)
    {Y : ToralPoint D (SeparableClosure F)} (hy : toralOrbit S Y = b.val) :
    algebraicExtensionAddValuation F (SeparableClosure F)
      (ToralPoint.rootProduct (D := A.H) (Y.comp A.restrict.e.toLinearMap)) =
      ((PrincipalOrders.order (inducedDiscriminant hx A true)
        (B.twist.P.markedPoint true).basePlace : ℝ) : WithTop ℝ) := by
  have h := (marked_normalized (B := B) true).value_eq (inducedDiscriminant_ne_zero hx A ha)
  change algebraicExtensionAddValuation F (SeparableClosure F)
    (B.twist.localChart true (inducedDiscriminant hx A true).val) = _ at h
  rw [inducedDiscriminant_apply, comp_aeval_apply] at h
  rw [← A.aeval_common E B.data.T (hb Y hy)]
  exact h

theorem induced_split_order : algebraicExtensionAddValuation F (SeparableClosure F)
    (B.splitAuxiliary.chart (inducedDiscriminant hx A B.splitAuxiliary.side).val) = 0 := by
  let o := B.twist.P.markedPoint false
  let v := AddValuation.comap (B.twist.E.embed.comp o.baseSeries).toRingHom
    (algebraicExtensionAddValuation F (SeparableClosure F))
  have h : NormalizedAt o.basePlace v := marked_normalized (B := B) false
  have he : o.basePlace = centre v h.1 := Ideal.IsMaximal.eq_of_le inferInstance
    (centre_isPrime v h.1).ne_top fun b hb => lt_of_lt_of_le zero_lt_one (h.2.1 b hb)
  have hnm : inducedDiscriminant hx A false ∉ o.basePlace := fun hm =>
    lowerDiscriminant_notMem_false hx o (o.basePlace.mem_of_dvd (inducedDiscriminant_dvd hx A false) hm)
  rw [he] at hnm
  change v (inducedDiscriminant hx A false) = 0
  exact le_antisymm (not_lt.mp (show ¬ 0 < v (inducedDiscriminant hx A false) from hnm))
    (h.1 (inducedDiscriminant hx A false))

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
