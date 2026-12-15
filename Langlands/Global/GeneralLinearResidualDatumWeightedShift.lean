import Langlands.Global.GeneralLinearResidualDatumIntervalLabels

/-! # Weighted singleton shifts in the datum Gram formula -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour

variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    (i : Fin C.l) (D : HeightIntervalChart b) (f : (Fin b → ℝ) → ℂ)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Pairing on an interval plane with both profile transforms included. -/
def weightedEntry (x : D.Centre) (τ : Equiv.Perm (Fin b)) (g : E → ℂ) :=
  D.planeEntry x τ (C.weightedPlaneKernel i D f x g)

/-- The part contributed by the original profile transforms at a singleton pole. -/
def poleWeight (x : D.Centre) (t : Fin D.k) {u : E} (hu : ‖u‖ = 1)
    (c : ℝ) (h : Fin D.k) (v : E) : ℂ :=
  let w := ((unitLineCoordinates u hu).symm v).1
  C.laplaceWeight f i (D.lineParameter x u w (singletonLinePole D.hm x t c h w))

theorem weightedEntry_shift {f : (Fin b → ℝ) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (x : D.Centre) {t : Fin D.k} (ht : D.m t = 1)
    {u : E} (hu : ‖u‖ = 1) {c : ℝ} (hc : 0 < c)
    (hdir : ∀ h ≠ t, intervalCentreDifference D.hm t h u = c)
    (S : Finset (Fin D.k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {l r : ℝ} (hlr : l ≤ r) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) (τ : Equiv.Perm (Fin b))
    (hrank : ∀ h : S, D.d t = D.d h)
    (hcross : ∀ h ∈ S, l < (singletonLinePole D.hm x t c h 0).re ∧
      (singletonLinePole D.hm x t c h 0).re < r)
    (hg : ∀ᵐ w, DifferentiableOn ℂ (g w) (Icc l r ×ℂ univ))
    (hm : Measurable (Function.uncurry g)) (hp : HasIntervalCentreStripGrowth hu l r g) :
    let R := fun (w : (ℝ ∙ u)ᗮ) ζ => g w ζ / ∏ h ∈ S, singletonLineFactor D.hm x u t h w ζ
    let K := singletonPlaneResidueCoefficient D.hm x t hu c S g
    let p := (intervalCentreEuclideanEquiv D.m D.d D.hm).symm u
    C.weightedEntry i D f (x + r • p) τ (intervalCentreWallIntegrand hu R r) =
      C.weightedEntry i D f (x + l • p) τ (intervalCentreWallIntegrand hu R l) + (2 * Real.pi : ℂ) •
        ∑ h ∈ S.attach, (√((D.m t : ℝ) * (D.m h : ℝ) / ((D.m t : ℝ) + (D.m h : ℝ))) : ℂ) •
          D.poleEntry x (hrank h) hu c τ (C.poleWeight i D f x t hu c h * K h) := by
  intro R K p
  let G := fun (w : (ℝ ∙ u)ᗮ) ζ => C.laplaceWeight f i (D.lineParameter x u w ζ) * g w ζ
  obtain ⟨hG, hGm, hGp⟩ := C.laplaceWeight_mul_strip hf hs i D hD x hu hg hm hp
  have hshift := D.wallEntry_shift x ht hu hc hdir S htS hsep hclose hlr G τ hrank hcross hG hGm hGp
  dsimp only at hshift
  have hw (s : ℝ) : D.wallEntry x hu τ (fun w ζ => G w ζ /
      ∏ h ∈ S, singletonLineFactor D.hm x u t h w ζ) s =
      C.weightedEntry i D f (x + s • p) τ (intervalCentreWallIntegrand hu R s) := by
    rw [D.wallEntry_eq_planeEntry, weightedEntry]
    congr 1
    funext v
    simp only [intervalCentreWallIntegrand, weightedPlaneKernel, G, R, p,
      D.lineParameter_eq_planeParameter x hu, mul_div_assoc]
  have hk (h : Fin D.k) : singletonPlaneResidueCoefficient D.hm x t hu c S G h =
      C.poleWeight i D f x t hu c h * K h := by
    funext v
    simp only [K, G, singletonPlaneResidueCoefficient, Pi.mul_apply, poleWeight, mul_div_assoc]
  simp only [hw, hk] at hshift
  exact hshift

variable {n : ℕ} {m e : Fin (n + 1) → ℕ} (hm : ∀ j, 0 < m j) (he : ∀ j, 0 < e j)
    (slots : Fin b ≃ (Σ j, Fin (m j)))

theorem weightedPole_eq_joined (x : IntervalCentreSpace m e)
    {t : Fin (n + 1)} (ht : m t = 1) (h : Fin n) (hrank : e t = e (t.succAbove h))
    {u : IntervalCentreEuclideanSpace m e} (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdir : intervalCentreDifference hm t (t.succAbove h) u = c)
    (τ : Equiv.Perm (Fin b)) (K : IntervalCentreEuclideanSpace m e → ℂ) :
    let A : HeightIntervalChart b := ⟨n + 1, Nat.succ_pos _, m, e, hm, he, slots⟩
    let B := joinedHeightIntervalChart hm he slots t h
    let x₀ := singletonCrossingBase hm x t (t.succAbove h) u
    let x' := intervalCentreJoinBase hm t h hrank x₀
      (singletonCrossingBase_difference hm x ht (hdir.symm ▸ hc))
    let J := intervalCentreJoinIsometry hm t h hrank
    A.poleEntry x hrank hu c τ (C.poleWeight i A f x t hu c (t.succAbove h) * K) =
      C.weightedEntry i B f x' τ (fun v => K (J v).val) := by
  subst c
  intro A B x₀ x' J
  rw [poleEntry_eq_joinedPlaneEntry hm he slots x ht h hrank hu hc]
  unfold weightedEntry
  congr 1
  funext v
  simp only [Pi.mul_apply, weightedPlaneKernel, poleWeight]
  congr 2
  funext j
  let w := ((unitLineCoordinates u hu).symm (J v).val).1
  have ha := intervalCentreLine_singletonPole_join hm x ht h hrank hc w
  dsimp only at ha
  have hw : singletonCrossingProjection hm (t.ne_succAbove h) hrank hc w = J v :=
    singletonCrossingProjection_unitLine hm x (t.ne_succAbove h) hrank hu hc (J v)
  rw [hw, show (intervalCentreJoinIsometry hm t h hrank).symm (J v) = v from
    J.symm_apply_apply v] at ha
  exact intervalJoinSlotEquiv_array m t h _ _ ha.1 ha.2 (slots j)

end Langlands.Global.GeneralLinearResidual.DatumGramContour
