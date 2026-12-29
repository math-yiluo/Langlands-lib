import Langlands.Endoscopy.Weighted.DiagonalDensityProduct
import Langlands.Endoscopy.Weighted.DiagonalInducedOrders
import Langlands.Endoscopy.Weighted.InducedCellLabels

/-! # Normalization on induced rows of the diagonal product -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial GroupScheme CentralProjection
open scoped ValuativeRel RationalLie CategoryTheory.MonObj
universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency.types false

namespace RootInduction.DiagonalModel
variable {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}
  {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]
  {r : ℕ} [NeZero r] {B : E.DiagonalModel π r} (L : E.LocalData A π e)
  (hw : ¬ p ∣ Nat.card D.datum.weylGroup) (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber)
  (he : InvariantFrame σ e) (H : AuxiliaryInputs.{u,v,a,b,c,w} p)
  {Z : ToralPoint D (SeparableClosure F)} {N m : ℕ} {J : B.Jet Z N}
  {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x)
  (R : TameResultant B.k D.datum E.endoscopicDatum)

variable {i : Node S} (U : InducedDatum ρ i)
  (g : L.LocalFactor.{u,u,u} hw hg hc → ℝ)

/-- A factor on auxiliary places with the half-density of a given induced system. -/
def HasNodeDensity (L : E.LocalData A π e) (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hg : ¬ p ∣ Nat.card Γ) (hc : E.HasChamber) (U : InducedDatum ρ i)
    (g : L.LocalFactor.{u,u,u} hw hg hc → ℝ) : Prop :=
  ∀ (W : L.LocalFactor.{u,u,u} hw hg hc) {q d n : ℕ}, residueCardinality W.K = q ^ d →
    algebraicExtensionAddValuation W.K (SeparableClosure W.K)
      (ToralPoint.rootProduct (D := U.H) (W.Z.comp U.restrict.e.toLinearMap)) =
        ((n : ℝ) : WithTop ℝ) → DensityAt q (d * n) (g W)

theorem topFactor_density (j : E.Row) :
    HasNodeDensity L hw hg hc (A j) (fun W => W.topFactor j) := by
  intro W q d n h hν
  exact (W.X.induced j).U.densityAt (((A j).restrict.along W.f).map_rep W.hz) h hν

theorem lowerFactor_density (P : L.C.invariantCut.Interval) (hn : P ≠ ⊤)
    (hr : (L.C.invariantCut.cuts E).Admits P i) :
    HasNodeDensity L hw hg hc (L.lowerModel hw hg hc P i hr).datum
      (fun W => W.lowerFactor P hn i hr) := by
  intro W q d n h hν
  let Y := L.lowerModel hw hg hc P i hr
  exact (W.X.lower P hn i hr).U.densityAt ((Y.datum.restrict.along W.f).map_rep W.hz) h hν

namespace Branch
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] [Algebra B.k K] [Algebra B.k (SeparableClosure K)]
  [IsScalarTower B.k K (SeparableClosure K)] {Δ : Type u} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} (P : B.Branch δ) (hΔ : ¬ p ∣ Nat.card Δ)
  (hs : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1)

theorem localFactor_induced (hg' : HasNodeDensity L hw hg hc U g) {n : ℕ}
    (hv : algebraicExtensionAddValuation K (SeparableClosure K)
      (P.chart (inducedDiscriminant hx U P.side).val) = ((n : ℝ) : WithTop ℝ)) :
    DensityAt (Nat.card B.k) (P.degree * n) (g (P.localFactor L hw hg hc he H hx R hΔ hs)) := by
  let W := P.localFactor L hw hg hc he H hx R hΔ hs
  have hz := P.localFactor_represents L hw hg hc he H hx R hΔ hs W.Z W.hz
  have h := U.aeval_common E B.data.T hz
  rw [P.polynomial] at h
  rw [inducedDiscriminant_apply, h] at hv
  exact hg' W P.cardinality hv

end Branch

namespace BranchList
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)
    {b : RegularParameter π ρ S}

theorem exceptionalFactor_induced (hg' : HasNodeDensity L hw hg hc U g)
    (ha : B.lowerDiscriminant true hx ≠ 0) (q : ↥(B.exceptionalPlaces hx)) :
    DensityAt (Nat.card B.k) (B.twist.P.closedDegree true (T.upper q) *
      PrincipalOrders.order (inducedDiscriminant hx U true) q.val)
      (g (T.exceptionalFactor L hw hg hc he H R ht q)) := by
  have hv := (T.branch q).value_eq (inducedDiscriminant_ne_zero hx U ha)
  rw [← T.contracts q] at hv
  exact (T.branch q).toBranch.localFactor_induced L hw hg hc he H hx R U g (T.branch q).tame
    (T.order ht q).2 hg' hv

theorem combined_density (hg' : HasNodeDensity L hw hg hc U g)
    (ha : B.lowerDiscriminant true hx ≠ 0) {z : ℝ}
    (hz : DensityAt (Nat.card B.k) (1 * PrincipalOrders.order (inducedDiscriminant hx U true)
      (B.twist.P.markedPoint true).basePlace) z) :
    DensityAt (residueCardinality F) (m * B.twist.P.projectionDegree * Nat.card i.val)
      (z * ((T.factors L hw hg hc he H R ht).map g).prod) := by
  have hf := DensityAt.prod T.places (T.exceptionalFactor_induced L hw hg hc he H R U g ht hg' ha)
  have hs := B.splitAuxiliary.localFactor_induced L hw hg hc he H hx R U g
    (by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one)
    ((splitAuxiliary_order hx R).le.trans zero_le_one) hg'
    (n := 0) (by rw [Nat.cast_zero, WithTop.coe_zero]; exact induced_split_order hx U)
  have h := hz.mul (hs.mul hf)
  rw [one_mul, Nat.mul_zero, zero_add, T.inducedTotalOrder U ha, B.card, Nat.card_congr U.index] at h
  rw [factors, List.map_cons, List.prod_cons, List.map_map]
  exact h

theorem node_density (ha : B.lowerDiscriminant true hx ≠ 0) (hb : B.Represents x b)
    (P : L.C.invariantCut.Interval) (hr : (L.C.invariantCut.cuts E).Admits P i) :
    DensityAt (residueCardinality F) (m * B.twist.P.projectionDegree * Nat.card i.val)
      (LocalData.LocalFactor.nodeFactor (T.factors L hw hg hc he H R ht) b P i hr) := by
  obtain ⟨Y, hy, _⟩ := b.property.1
  have hd : residueCardinality F = Nat.card B.k ^ 1 := by rw [pow_one, B.card]
  unfold LocalData.LocalFactor.nodeFactor
  split
  next hn =>
    let j : E.Row := ⟨i, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hn]; exact hr⟩
    have hz := (L.Ui j).densityAt ((A j).restrict.map_rep hy) hd (induced_retained_order hx (A j) ha hb hy)
    exact T.combined_density L hw hg hc he H R (A j) _ ht (topFactor_density L hw hg hc j) ha hz
  next hn =>
    let X := L.lowerModel hw hg hc P i hr
    have hz := X.U.densityAt (X.datum.restrict.map_rep hy) hd (induced_retained_order hx X.datum ha hb hy)
    exact T.combined_density L hw hg hc he H R X.datum _ ht (lowerFactor_density L hw hg hc P hn hr) ha hz

theorem node_normalization (ha : B.lowerDiscriminant true hx ≠ 0) (hb : B.Represents x b)
    (hm : Even m) (P : L.C.invariantCut.Interval) (hr : (L.C.invariantCut.cuts E).Admits P i) :
    (residueCardinality F : ℝ) ^ (m / 2 * B.twist.P.projectionDegree * Nat.card i.val) *
      LocalData.LocalFactor.nodeFactor (T.factors L hw hg hc he H R ht) b P i hr = 1 := by
  apply (T.node_density L hw hg hc he H R ht ha hb P hr).scale
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hm.two_dvd]

end BranchList
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
