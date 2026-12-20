import Langlands.Endoscopy.Weighted.LocalPairedTransfer
import Langlands.Endoscopy.Weighted.InducedLieTowerProof
import Langlands.Endoscopy.Weighted.PairedTransferProof
import Langlands.Endoscopy.Weighted.OrdinaryEvaluation
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof

/-! # Applying the local facet comparison throughout both stable recursions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard Langlands.Ngo.Nonstandard GeometricLie

universe a x y b z t g d u v w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
/-- Compare the constant weights at each node using a common toral label.
Support in each field uses only the corresponding toral integrality test. -/
theorem LocalInducedModels.comparison {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {P : LabelField π₀ π} {Q : LabelField π₀ π'}
    {X : ∀ p : RegularParameter π r S, RegularLieTower.{u,g,u,u,0,w,u,a,y} p}
    {Y : ∀ q : RegularParameter π' r S, RegularLieTower.{v,g,v,v,0,w,v,a,y} q}
    (h : LocalInducedModels X Y) {N : ℕ} (hg : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ A.X ≤ N) (H : WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w})
    (hF : OrdinaryKernelStatement.{u}) (hL : OrdinaryKernelStatement.{v})
    (hT : ToralIntegralStatement.{u}) (hT' : ToralIntegralStatement.{v}) :
    RegularLieTower.OrdinaryComparison P Q X Y ∧ (∀ p, (X p).Supported) ∧
      ∀ q, (Y q).Supported := by
  obtain ⟨D, R, R', rfl, rfl, hl⟩ := h
  obtain ⟨hX, hY, _, hcomp⟩ := inducedLieTower P Q R R' N hg hr
  refine ⟨hcomp ?_, hX ?_, hY ?_⟩
  · intro i p q hm hp hq
    obtain ⟨V, hv, hv', hdim, e, C, C', U, U', he, he', hi, hi', hs, hs', hc, hc'⟩ := hl i
    have hstd := R.standard i
    have hstd' := R'.standard i
    rw [he] at hstd
    rw [he'] at hstd'
    rw [he, he']
    have hri := (D.restrict i).e.finrank_eq.trans_le hr
    have hu := hg.weyl_unit hri (D.action i)
    obtain ⟨l, x, y, hx, hy, hl, hl'⟩ := hm.common_lift
    obtain ⟨B⟩ := LocalLieFamily.OrdinaryChart.nonempty U hc p _ hx
    obtain ⟨B'⟩ := LocalLieFamily.OrdinaryChart.nonempty U' hc' q _ hy
    have hB := conjugateToralChart (D.T i) (D.action i) π.proj C.P C.L.weight
    have hB' := conjugateToralChart (D.T i) (D.action i) π'.proj C'.P C'.L.weight
    let Z := B.labelled hB hl
    let Z' := B'.labelled hB' hl'
    -- Both compact subgroup indices are computed by the same label.
    have idx := (labelledTorusIndex _ _ P.grading π.proj π₀ x l Z.characters B.hm.1 hu
      P.matches_quotient hl Z.chart).1.trans
        (labelledTorusIndex _ _ Q.grading π'.proj π₀ y l Z'.characters B'.hm.1 hu
          Q.matches_quotient hl' Z'.chart).1.symm
    refine Z.compared Z' B.hm.1 B'.hm.1 U.family U'.family p q B.index B'.index
      (labelLatticeAction _ _ P.grading π.proj π₀ x l Z.characters)
      (labelLatticeAction _ _ Q.grading π'.proj π₀ y l Z'.characters) hu idx
      (B.evaluates_one.presents hB hl hF hs) (B'.evaluates_one.presents hB' hl' hL hs')
      (dim := C.specialDim) C.specialCount_pos ?_
    intro c c' z hz hzc hzc'
    refine (H P Q U U' hg hri hi hstd hi' hstd' hp hq hl hl' B B' c c' z hz hzc hzc').trans ?_
    -- The hyperspecial factor cancels in the second field for either choice of mass.
    rw [LieSumData.facetTerm_eq _ _ (hyperspecialMass_pos Nat.card_pos C'.specialCount_pos _),
      LieSumData.facetTerm_eq _ _ (hyperspecialMass_pos Nat.card_pos C.specialCount_pos _)]
    rfl
  · intro i
    obtain ⟨V, hv, hv', hdim, e, C, C', U, U', he, _⟩ := hl i
    rw [he]
    exact U.supported hT
  · intro i
    obtain ⟨V, hv, hv', hdim, e, C, C', U, U', _, he', _⟩ := hl i
    rw [he']
    exact U'.supported hT'

theorem localPairedTransfer {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : PairedLieEvaluation.{u,g,u,u,0,w,u,a,y,u,u,0,w,u,b,t} M π)
    (Y : PairedLieEvaluation.{v,g,v,v,0,w,v,a,y,v,v,0,w,v,b,t} M π') :
    LocalPairedTransferStatement M P Q X Y := by
  intro hlt hA hB HA HB hF hL hT hT'
  have hg := (pairedPrimeBound_conditions ψ (CharP.char_is_prime k _) hlt).1
  obtain ⟨ha, haF, haL⟩ := hA.comparison (P := P) (Q := Q) hg (le_max_left _ _) HA hF hL hT hT'
  obtain ⟨hb, hbF, hbL⟩ := hB.comparison (P := P) (Q := Q) hg (le_max_right _ _) HB hF hL hT hT'
  have hX : X.Supported := ⟨haF, hbF⟩
  have hY : Y.Supported := ⟨haL, hbL⟩
  obtain ⟨hm, _, h⟩ := pairedTransfer M P Q X Y hlt
  obtain ⟨hc, _, hxy, hyx, he⟩ := h ⟨ha, hb⟩
  exact ⟨hm, ⟨ha, hb⟩, hX, hY, hc, hxy hY, hyx hX, he hX hY⟩

end Langlands.Endoscopy.Weighted
