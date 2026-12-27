import Langlands.Stabilization.Geometric.LocalInducedComparison
import Langlands.Stabilization.Geometric.LocalIndividualGerms
import Langlands.Stabilization.Geometric.EllipticPlaces

/-! # Descent for a locally nonelliptic supplementary datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Local.Weighted Ordinary.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {B V : Type} [AddCommGroup V] [Module ℂ V]

/-- Over the finite support of the lower sum there are `k` lifts per
parameter. Extra ambient indices have zero contribution in this column. -/
def ParameterLifts (k : ℕ) (row : B → V) (lower : V) : Prop :=
  k ≠ 0 ∧ ∃ (n : ℕ) (term : Fin n → V) (lift : (Fin n × Fin k) ↪ B),
    (∀ b, b ∉ Set.range lift → row b = 0) ∧
    (∀ p, row (lift p) = term p.1) ∧ (∑ i, term i) = lower

theorem ParameterLifts.regroup [Fintype B] {k : ℕ} {row : B → V} {lower : V}
    (h : ParameterLifts k row lower) (d : ℝ) :
    ∑ b, ((↑(d / (k : ℝ))) : ℂ) • row b = (d : ℂ) • lower := by
  obtain ⟨hk, n, term, lift, hs, he, rfl⟩ := h
  have sum : ∑ b, row b = ∑ p : Fin n × Fin k, term p.1 :=
    (Fintype.sum_of_injective lift lift.injective _ _ hs (fun p => (he p).symm)).symm
  rw [← Finset.smul_sum, sum, Fintype.sum_prod_type, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  change (↑(d / (k : ℝ)) : ℂ) • (∑ _ : Fin k, term i) = (d : ℂ) • term i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hn]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M} {P : ComparisonDomain}
  {e : LocalWeightedDatum M (WeilAt F)} {laws : DescentLaws.{0}}

/-- Ordinary descent through a proper Levi of `M`, and stable descent
through the same diagram for each of the smaller ambient transfers.
The lift condition compares stable rows only. -/
structure NonellipticDescent (laws : DescentLaws.{0}) (P : ComparisonDomain)
    (t : LocalTriplet X) (L : SourceLevi X M) (e : LocalWeightedDatum M (WeilAt F)) where
  nonelliptic : ¬ e.datum.IsElliptic
  R : SourceSpace F
  r : LocalWeightedDatum R (WeilAt F)
  elliptic : r.datum.IsElliptic
  transport : stableGeom e.Y →ₗ[ℂ] stableGeom r.Y
  A : Type
  [normA : NormedAddCommGroup A]
  [innerA : InnerProductSpace ℝ A]
  [finiteA : FiniteDimensional ℝ A]
  J : Type
  [finiteJ : Fintype J]
  D : InducedDiagram t L R A J
  induction : ∀ δ : stableGeom e.Y, e.transfer.dualMap δ.val =
    (D.inner.constant laws).dualMap (r.transfer.dualMap (transport δ).val)
  C : ∀ j, ComparisonInputs (D.s j) (D.lower j)
  selected : ∀ j, D.d j ≠ 0 → P (C j)
  i : ∀ j, (C j).E.Idx
  rows : ∀ j, stableGeom e.Y →ₗ[ℂ] stableGeom ((C j).E.levi (i j)).Y
  compatible : ∀ j, D.d j ≠ 0 → ∀ δ : stableGeom e.Y,
    ((C j).E.levi (i j)).transfer.dualMap (rows j δ).val =
      r.transfer.dualMap (transport δ).val
  W : Type
  [groupW : Group W]
  ZG : Subgroup W
  ZM : Subgroup W
  ZL : J → Subgroup W
  B : Type
  [finiteB : Fintype B]
  target : B → LocalWeightedDatum X (WeilAt F)
  smaller : ∀ b, SmallerTarget (target b).Y t.dimSC
  lower : ∀ b, stableGeom e.Y →ₗ[ℂ] Dist (target b).Y.tests
  column : ∀ j, B → stableGeom e.Y →ₗ[ℂ] Dist (D.Y j).tests
  stable : ∀ b δ, (target b).transfer.dualMap (lower b δ) =
    ∑ j, (D.e ZG ZM ZL j : ℂ) • ((D.upper j).constant laws).dualMap (column j b δ)
  lifts : ∀ j, D.d j ≠ 0 → ∀ δ, ParameterLifts (ZG.relIndex (ZM ⊓ ZL j))
    (fun b => column j b δ)
    (((C j).E.ambient (i j)).individual ((C j).stable (i j)) (rows j δ).val)

attribute [instance] NonellipticDescent.normA NonellipticDescent.innerA
  NonellipticDescent.finiteA NonellipticDescent.finiteJ NonellipticDescent.groupW
  NonellipticDescent.finiteB

namespace NonellipticDescent

variable (N : NonellipticDescent laws P t L e)

def properSum : stableGeom e.Y →ₗ[ℂ] Dist X.tests :=
  ∑ b, (N.target b).transfer.dualMap.comp (N.lower b)

def Ordinary (I : InvariantInputs L) : Prop :=
  ∀ δ : stableGeom e.Y, I.integral
    ((N.D.inner.constant laws).dualMap (N.r.transfer.dualMap (N.transport δ).val)) =
    ∑ j, (N.D.d j : ℂ) • ((N.D.upper j).constant laws).dualMap
      ((N.C j).invariant.integral (N.r.transfer.dualMap (N.transport δ).val))

/-- Arthur's two defining equations in the quasi-split case with
`E = E⁰`. The multiplicity counts the supplementary terms. -/
def Equations (I : InvariantInputs L) (IE S : stableGeom e.Y →ₗ[ℂ] Dist X.tests) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ δ : stableGeom e.Y,
    IE δ = N.properSum δ + (m : ℂ) • S δ ∧ IE δ = I.integral (e.transfer.dualMap δ.val)

theorem ambient_zero (j : N.J) (hj : N.D.aL j = N.D.aG) : N.D.d j = 0 := by
  let H : EndoscopicHeights N.A := ⟨N.D.aG, N.D.aM, N.D.aR, N.D.gm, N.D.strict.le⟩
  unfold InducedDiagram.d
  rw [hj]
  exact H.ambient_zero N.D.strict.ne'

theorem regroup (j : N.J) (δ : stableGeom e.Y) :
    ∑ b, (N.D.e N.ZG N.ZM N.ZL j : ℂ) • N.column j b δ =
      (N.D.d j : ℂ) • ((N.C j).E.ambient (N.i j)).individual
        ((N.C j).stable (N.i j)) (N.rows j δ).val := by
  have he := (descentGeometryLaws N.A _ _ _ _ N.D.gm N.D.strict.le (N.D.gl j)
    (N.D.lr j)).2.2.2 N.W N.ZG N.ZM (N.ZL j)
  simp only [InducedDiagram.e, he]
  by_cases hz : N.D.d j = 0
  · unfold InducedDiagram.d at hz
    simp [InducedDiagram.d, hz]
  exact (N.lifts j hz δ).regroup (N.D.d j)

theorem properSum_eq (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {I : InvariantInputs L} (ord : N.Ordinary I) (δ : stableGeom e.Y) :
    N.properSum δ = I.integral (e.transfer.dualMap δ.val) := by
  rw [N.induction, ord, properSum, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, N.stable]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have sum := congrArg ((N.D.upper j).constant laws).dualMap (N.regroup j δ)
  simp only [map_sum, map_smul] at sum
  rw [sum]
  by_cases hz : N.D.d j = 0
  · simp [hz]
  have hc := ih.1 (N.D.s j) (N.D.prior_of_d j hz) (N.D.lower j) (N.C j) (N.selected j hz)
  have hd := individualDifference_zero (N.C j) (N.i j) hc (N.rows j δ).property
  rw [individualDifference, LinearMap.sub_apply, LinearMap.comp_apply,
    sub_eq_zero, N.compatible j hz] at hd
  rw [hd]

theorem supplementary_zero (ih : LocalInductionHypotheses (ComparisonAssertion P) t L)
    {I : InvariantInputs L} (ord : N.Ordinary I)
    {IE S : stableGeom e.Y →ₗ[ℂ] Dist X.tests} (eqs : N.Equations I IE S) :
    S = 0 := by
  obtain ⟨m, hm, he⟩ := eqs
  apply LinearMap.ext
  intro δ
  obtain ⟨hs, hi⟩ := he δ
  rw [hi, N.properSum_eq ih ord, eq_comm, add_eq_left] at hs
  exact (smul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end NonellipticDescent
end Langlands.Stabilization.Geometric
