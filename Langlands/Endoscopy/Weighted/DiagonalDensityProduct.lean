import Langlands.Endoscopy.Weighted.DiagonalBranchOrders
import Langlands.Endoscopy.Weighted.DiagonalPlaceFactors
import Langlands.Endoscopy.Weighted.CellDiscriminantOrder

/-! # Product of the ambient discriminant half-densities -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo LocalField InvariantCoordinates MvPolynomial GroupScheme
open scoped ValuativeRel RationalLie CategoryTheory.MonObj
universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 16000

/-- Positive half-density of discriminant exponent `n` over the field of size `q`. -/
def DensityAt (q n : ℕ) (d : ℝ) : Prop := 0 < d ∧ d ^ 2 * (q : ℝ) ^ n = 1

namespace DensityAt
variable {q m n : ℕ} {x y : ℝ}

theorem mul (hx : DensityAt q m x) (hy : DensityAt q n y) : DensityAt q (m+n) (x*y) := by
  refine ⟨mul_pos hx.1 hy.1, ?_⟩
  rw [mul_pow, pow_add, mul_mul_mul_comm, hx.2, hy.2, one_mul]

theorem prod {α : Type*} (l : List α) {f : α → ℝ} {g : α → ℕ}
    (h : ∀ i, DensityAt q (g i) (f i)) : DensityAt q (l.map g).sum (l.map f).prod := by
  induction l with
  | nil => simp [DensityAt]
  | cons i l ih => exact (h i).mul ih

theorem scale (hx : DensityAt q m x) (hm : m = 2 * n) : (q : ℝ) ^ n * x = 1 := by
  have hs : ((q : ℝ) ^ n * x) ^ 2 = 1 := by
    rw [mul_pow, mul_comm, ← pow_mul, Nat.mul_comm n, ← hm, hx.2]
  refine (sq_eq_one_iff.mp hs).resolve_right ?_
  have hn := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) q) n) hx.1.le
  linarith

end DensityAt

namespace LocalLieFamily
attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum.{a,b,c}}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)

theorem densityAt {b : RegularParameter π ρ S} {Y : ToralPoint D (SeparableClosure F)}
    (hy : toralOrbit S Y = b.val) {n q d : ℕ} (hc : residueCardinality F = q ^ d)
    (hv : algebraicExtensionAddValuation F (SeparableClosure F) Y.rootProduct = ((n : ℝ) : WithTop ℝ)) :
    DensityAt q (d * n) (U.halfDensity b) := by
  refine ⟨U.discriminantFactor_pos b (U.distinguished b), ?_⟩
  have h := U.halfDensity_sq_mul_pow hy hv
  rwa [hc, Nat.cast_pow, ← pow_mul] at h

end LocalLieFamily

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

namespace Branch
variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p] [Algebra B.k K] [Algebra B.k (SeparableClosure K)]
  [IsScalarTower B.k K (SeparableClosure K)] {Δ : Type u} [Group Δ] [Finite Δ]
  {δ : UnramifiedQuotient K Δ} (P : B.Branch δ) (hΔ : ¬ p ∣ Nat.card Δ)
  (hs : algebraicExtensionAddValuation K (SeparableClosure K)
    (aeval (P.values x) (E.reducedDiscriminant B.data.T R)) ≤ 1)

theorem localFactor_density {n : ℕ}
    (hv : algebraicExtensionAddValuation K (SeparableClosure K)
      (P.chart (B.lowerDiscriminant P.side hx).val) = ((n : ℝ) : WithTop ℝ)) :
    DensityAt (Nat.card B.k) (P.degree * n)
      (P.localFactor L hw hg hc he H hx R hΔ hs).originalFactor := by
  let W := P.localFactor L hw hg hc he H hx R hΔ hs
  have hz := P.localFactor_represents L hw hg hc he H hx R hΔ hs W.Z W.hz
  have h := E.aeval_ambientDiscriminant B.data.T hz
  rw [P.polynomial] at h
  rw [lowerDiscriminant_apply, h] at hv
  exact W.X.U.densityAt (E.localProjects W.f W.b W.Z W.hz) P.cardinality hv

end Branch

theorem split_ambient_order : algebraicExtensionAddValuation F (SeparableClosure F)
    (B.splitAuxiliary.chart (B.lowerDiscriminant B.splitAuxiliary.side hx).val) = 0 := by
  let o := B.twist.P.markedPoint false
  let a := o.baseSeries (B.lowerDiscriminant false hx)
  have ha : PowerSeries.constantCoeff a ≠ 0 :=
    mt (o.mem_basePlace_iff_constantCoeff _).mpr (lowerDiscriminant_notMem_false hx o)
  obtain ⟨b, hb⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ha)).exists_right_inv
  have h := congrArg (fun z => algebraicExtensionAddValuation F (SeparableClosure F)
    (B.twist.E.embed z)) hb
  rw [map_mul, AddValuation.map_mul, map_one, AddValuation.map_one] at h
  exact le_antisymm ((le_add_of_nonneg_right (B.twist.E.integral b)).trans h.le)
    (B.twist.E.integral a)

namespace BranchList
variable {hx} (T : B.BranchList p hx) (ht : Transverse.{u,v,u} B R x)
    {b : RegularParameter π ρ S}

theorem exceptionalFactor_density (ha : B.lowerDiscriminant true hx ≠ 0)
    (q : ↥(B.exceptionalPlaces hx)) :
    DensityAt (Nat.card B.k) (B.twist.P.closedDegree true (T.upper q) *
      PrincipalOrders.order (B.lowerDiscriminant true hx) q.val)
      (T.exceptionalFactor L hw hg hc he H R ht q).originalFactor := by
  have hv := (T.branch q).value_eq ha
  rw [← T.contracts q] at hv
  exact (T.branch q).toBranch.localFactor_density L hw hg hc he H hx R (T.branch q).tame
    (T.order ht q).2 hv

theorem original_density (ha : B.lowerDiscriminant true hx ≠ 0) (hb : B.Represents x b) :
    DensityAt (residueCardinality F) (m * B.twist.P.projectionDegree * Nat.card D.I)
      (L.U.halfDensity (E.image b) *
        ((T.factors L hw hg hc he H R ht).map LocalData.LocalFactor.originalFactor).prod) := by
  have hf := DensityAt.prod T.places (T.exceptionalFactor_density L hw hg hc he H R ht ha)
  have hs := B.splitAuxiliary.localFactor_density L hw hg hc he H hx R
    (by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one)
    ((splitAuxiliary_order hx R).le.trans zero_le_one)
    (n := 0) (by rw [Nat.cast_zero, WithTop.coe_zero]; exact split_ambient_order hx)
  obtain ⟨Y, hy, _⟩ := b.property.1
  have hv := (retainedOrder_eq hx hb hy).symm.trans (retainedOrder_ideal ha)
  have hc' : residueCardinality F = Nat.card B.k ^ 1 := by rw [pow_one, B.card]
  have hr := L.U.densityAt (E.projects b Y hy) hc' hv
  have h := hr.mul (hs.mul hf)
  rw [one_mul, Nat.mul_zero, zero_add, T.totalOrder ha, B.card] at h
  rw [factors, List.map_cons, List.prod_cons, List.map_map]
  exact h

theorem original_normalization (ha : B.lowerDiscriminant true hx ≠ 0) (hb : B.Represents x b) (hm : Even m) :
    (residueCardinality F : ℝ) ^ (m / 2 * B.twist.P.projectionDegree * Nat.card D.I) *
      (L.U.halfDensity (E.image b) *
        ((T.factors L hw hg hc he H R ht).map LocalData.LocalFactor.originalFactor).prod) = 1 := by
  apply (T.original_density L hw hg hc he H R ht ha hb).scale
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hm.two_dvd]

end BranchList
end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
