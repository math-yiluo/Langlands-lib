import Langlands.Endoscopy.SimultaneousTransfer.NormCentralizerMap
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction
import Langlands.Endoscopy.SimultaneousTransfer.ChartNorm

/-! # Centralizer correspondences under translated inclusions -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy
open Langlands.GroupScheme GaloisPointComparison SimultaneousTransfer
open private Langlands.Endoscopy.MW.LeviNorm.move Langlands.Endoscopy.MW.LeviNorm.Inclusion.geom_mul
  from Langlands.Endoscopy.MW.LeviNormProof

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

variable {F : Type u} [Field F] {G M H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
  {α : G ≅ G} {β : M ≅ M} {θ : H ≅ H} {φ : J ≅ J}

local notation "up" => baseChangeBasePoint (toAlgebraicClosure F)

namespace SimultaneousTransfer.NormData

/-- Rational points satisfying the two sets of equations in one geometric norm diagram. -/
def CentralizerPair (N : NormData α θ) (δ : rationalPoints H) (p u : rationalPoints G)
    (v : rationalPoints H) : Prop := N.chart.CentralizerPair (up H δ) (up G p) (up G u) (up H v)

theorem CentralizerPair.unique [CharZero F] {N : NormData α θ} {δ v v' : rationalPoints H}
    {p u : rationalPoints G} (m : RegularModel α p) (h : N.CentralizerPair δ p u v)
    (h' : N.CentralizerPair δ p u v') : v = v' := by
  obtain ⟨m'⟩ := m.geometric
  apply StableRepresentatives.ext_injective
  rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint]
  exact NormChart.CentralizerPair.unique N.weyl m' h h'

end SimultaneousTransfer.NormData

namespace MW.LeviNorm

private theorem change_coord {A B : Type u} [Group A] [Group B] (i : A →* B) (a b c : A) (x d : B)
    (h : a * b * a⁻¹ = c) (e : i c = x⁻¹ * d * x) :
    x * i a * i b * (x * i a)⁻¹ = d := by
  rw [← h, map_mul, map_mul, map_inv] at e
  calc
    _ = x * (i a * i b * (i a)⁻¹) * x⁻¹ := by group
    _ = d := by rw [e]; group

variable {L : Inclusion α β} {R : Inclusion θ φ}

theorem Aligned.centralizerPair {n : NormChart (geometricTwist β) (geometricTwist φ)}
    {N : NormChart (geometricTwist α) (geometricTwist θ)}
    (h : Aligned L R n N) {δ p b v} (hp : n.CentralizerPair δ p b v) :
    N.CentralizerPair (R.geometric δ) (L.geometric p) (L.linear b) (R.linear v) := by
  obtain ⟨s, r, x, y, u, hξ, hs, hr, he, he'⟩ := h
  obtain ⟨t, a, c, rfl, rfl, l, hb, hv⟩ := hp
  refine ⟨s t * u, x * L.linear a, y * R.linear c, ?_, ?_, s l, ?_, ?_⟩
  · exact Langlands.Endoscopy.MW.LeviNorm.move
      (Langlands.Endoscopy.MW.LeviNorm.Inclusion.geom_mul L) L.geom_conj hs he t a
  · rw [map_mul, ← hξ]
    exact Langlands.Endoscopy.MW.LeviNorm.move
      (Langlands.Endoscopy.MW.LeviNorm.Inclusion.geom_mul R) R.geom_conj hr he' _ c
  · exact change_coord L.linear a b _ x _ hb (hs l)
  · rw [← hξ]
    exact change_coord R.linear c v _ y _ hv (hr _)

omit [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] in
private theorem geom_up (L : Inclusion α β) (p : rationalPoints M) :
    L.geometric (up M p) = up G (L.rational p) := by
  have h := L.geom_extend p
  rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint] at h
  exact h

omit [IsAffineHom G.X.hom] [IsAffineHom M.X.hom] in
private theorem linear_up (L : Inclusion α β) (p : rationalPoints M) :
    L.linear (up M p) = up G (rationalPoints.map L.i p) := by
  have h := GaloisPointComparison.rationalExtend_map F (AlgebraicClosure F) L.i p
  rw [rationalExtend_eq_baseChangeBasePoint, rationalExtend_eq_baseChangeBasePoint] at h
  exact h.symm

/-- Translations act on the two twisted points. Only the group maps act
on the two ordinary coordinates. -/
theorem Aligned.rationalCentralizerPair {n : NormData β φ} {N : NormData α θ}
    (h : Aligned L R n.chart N.chart) {δ p b v} (hp : n.CentralizerPair δ p b v) :
    N.CentralizerPair (R.rational δ) (L.rational p) (rationalPoints.map L.i b)
      (rationalPoints.map R.i v) := by
  unfold NormData.CentralizerPair
  rw [← geom_up, ← geom_up, ← linear_up L, ← linear_up R]
  exact h.centralizerPair hp

end MW.LeviNorm
end Langlands.Endoscopy
