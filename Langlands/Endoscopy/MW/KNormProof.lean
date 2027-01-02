import Langlands.Endoscopy.MW.KNorm
import Langlands.Endoscopy.MW.KStableProof
import Langlands.Endoscopy.MW.KCentreGaloisProof
import Langlands.Endoscopy.MW.NormTransportProof
import Langlands.Endoscopy.SimultaneousTransfer.NormClass

/-! # Geometric matching in the components of a K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer
attribute [local instance] componentAffine componentFiniteType geometricAffine

namespace KSpace
open private P pt phi transfer_comp transfer_self map_action action_comp from
  Langlands.Endoscopy.MW.KStableProof
open private chart chart_twist chart_shift chart_comparison from
  Langlands.Endoscopy.MW.KCentreGaloisProof

variable (K : KSpace) (i j : K.family.Index)
local notation "Gi" => Component.G (MultipleGroup.component (KSpace.family K) i)
local notation "Gj" => Component.G (MultipleGroup.component (KSpace.family K) j)

private theorem chart_geomPoint (p : K.points) :
    chart Gi (K.geomPoint i p) = K.transfer i p :=
  (chart Gi).apply_symm_apply _

theorem geomPoint_self (x : (K.family.component i).points) :
    K.geomPoint i ⟨i, x⟩ = baseChangeBasePoint (toAlgebraicClosure ℝ) Gi x := by
  exact congrArg (chart Gi).symm (transfer_self K ⟨i, x⟩)

theorem geomPoint_comp (p : K.points) :
    K.geomPoint j p = NormTransport.shift (K.comparison j i) (K.shiftPoint j i)
      (K.geomPoint i p) := by
  apply (chart Gj).injective
  refine Eq.trans ?_ (map_mul (chart Gj)
    (rationalPoints.mapEquiv (K.comparison j i) (K.geomPoint i p)) (K.shiftPoint j i)).symm
  have h := (chart_comparison K j i (K.geomPoint i p)).trans
    (congrArg (phi K j i) (K.chart_geomPoint i p))
  have hs := (chart_shift K j i).trans (Category.id_comp _).symm
  exact ((K.chart_geomPoint j p).trans (transfer_comp K j i p)).trans
    (congrArg₂ (· * ·) h hs).symm

private theorem chart_conj (x : rationalPoints (geometricGroup Gi)) (p : K.points) :
    chart Gi ((rationalTwist (geometricTwist (K.θ i))).conj x (K.geomPoint i p)) =
      twistedAction (K.θ i) (chart Gi x)⁻¹ (K.transfer i p) := by
  change chart Gi (x⁻¹ * K.geomPoint i p * rationalPoints.mapEquiv (geometricTwist (K.θ i)) x) = _
  rw [map_mul, map_mul, map_inv, K.chart_geomPoint, chart_twist, twistedAction,
    GrpObj.inv_comp, inv_inv]

private theorem transfer_conj (p q : K.points) :
    K.Conjugate p q ↔ ∃ g : K.Geo i,
      K.transfer i q = twistedAction (K.θ i) g (K.transfer i p) := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨phi K i p.1 g, action_comp K i (p := q) (q := p) (y := g) hg⟩
  · rintro ⟨g, hg⟩
    refine ⟨phi K p.1 i g, ?_⟩
    change K.transfer p.1 q = twistedAction (K.θ p.1) _ (pt K p)
    rw [← transfer_self K, transfer_comp K p.1 i q, transfer_comp K p.1 i p, hg]
    exact map_action K p.1 i (𝟙 _) g (K.transfer i p)

theorem conjugate_iff_geomPoint (p q : K.points) :
    K.Conjugate p q ↔ ∃ x, (rationalTwist (geometricTwist (K.θ i))).conj x
      (K.geomPoint i p) = K.geomPoint i q := by
  rw [K.transfer_conj i]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(chart Gi).symm g⁻¹, (chart Gi).injective ?_⟩
    rw [K.chart_conj, K.chart_geomPoint, MulEquiv.apply_symm_apply, inv_inv, hg]
  · rintro ⟨x, hx⟩
    refine ⟨(chart Gi x)⁻¹, ?_⟩
    rw [← K.chart_geomPoint i q, ← hx, K.chart_conj]

variable {H : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom H.X.hom] {θ : H ≅ H}
  (N : NormData (K.θ i) θ)

theorem matches_fibre (δ : rationalPoints H) (p : K.points) (hp : K.NormMatches i N δ p)
    (q : K.points) : K.NormMatches i N δ q ↔ K.Conjugate p q := by
  rw [K.conjugate_iff_geomPoint i]
  constructor
  · intro hq
    exact normClass _ _ _ _ N.chart N.weyl _ _ _ hp hq
  · rintro ⟨x, hx⟩
    obtain ⟨t, y, z, hy, hz⟩ := hp
    exact ⟨t, y * x, z, by rw [TwistedSpace.conj_mul, hy]; exact hx, hz⟩

private theorem matches_transport :
    ∃ D : NormData (K.θ j) θ,
      NormTransport.Carries (K.comparison j i) (K.shiftPoint j i) N.chart D.chart ∧
      D.det = N.det ∧ (∀ δ, D.Strong δ ↔ N.Strong δ) ∧
      (∀ δ p, K.NormMatches j D δ p ↔ K.NormMatches i N δ p) ∧
      (∀ δ x, D.Related δ x ↔ K.NormMatches i N δ ⟨j, x⟩) := by
  obtain ⟨M, hM, hd, hw, hr, hs⟩ :=
    (normTransport (geometricTwist (K.θ i)) (geometricTwist (K.θ j)) (geometricTwist θ)
      (K.comparison j i) (K.shiftPoint j i) (K.comparison_twist j i)).2 N.chart
  let D : NormData (K.θ j) θ := ⟨M, hw.mpr N.weyl, N.det, N.nonzero, N.descends.trans hd.symm⟩
  have h (δ : rationalPoints H) (p : K.points) : K.NormMatches j D δ p ↔ K.NormMatches i N δ p := by
    unfold NormMatches
    rw [K.geomPoint_comp i j]
    exact hr _ _
  refine ⟨D, hM, rfl, fun δ => hs (baseChangeBasePoint (toAlgebraicClosure ℝ) H δ), h, ?_⟩
  intro δ x
  refine Iff.trans ?_ (h δ ⟨j, x⟩)
  unfold NormMatches
  rw [K.geomPoint_self]
  rfl

private def pairsEquiv (D : ∀ j, NormData (K.θ j) θ)
    (h : ∀ j δ x, (D j).Related δ x ↔ K.NormMatches i N δ ⟨j, x⟩) :
    (Σ j, ChartPairs (D j)) ≃ K.NormPairs i N where
  toFun z := ⟨(z.2.val.1, ⟨z.1, z.2.val.2⟩), z.2.property.1, z.2.property.2.1,
    (h z.1 _ _).mp z.2.property.2.2⟩
  invFun z := ⟨z.val.2.1, (z.val.1, z.val.2.2), z.property.1, z.property.2.1,
    (h z.val.2.1 _ _).mpr z.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end KSpace

theorem kNorm : KNormStatement := by
  intro K i H _ θ N
  refine ⟨K.matches_fibre i N, ?_, ?_⟩
  · intro δ p q h
    have hpq := (kStable K).2.2.1 p q h
    exact ⟨fun hp => (K.matches_fibre i N δ p hp q).mpr hpq,
      fun hq => (K.matches_fibre i N δ q hq p).mpr ((kStable K).1.symm hpq)⟩
  · choose D hD using fun j => K.matches_transport i j N
    exact ⟨D, hD, K.pairsEquiv i N D (fun j => (hD j).2.2.2.2), fun _ _ => rfl⟩

end Langlands.Endoscopy.MW
