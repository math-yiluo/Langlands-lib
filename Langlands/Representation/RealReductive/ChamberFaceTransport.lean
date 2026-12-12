import Langlands.Analysis.HolomorphicSystemAffinePath
import Langlands.Analysis.HolomorphicSystemRealExtension
import Langlands.Representation.RealReductive.ChamberFaceRegularDomain

/-! # Transport in the active directions of a chamber face -/

noncomputable section

open Langlands.Analysis Langlands.Shimura Set
open scoped BigOperators unitInterval

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {C : Type w}

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => C ⊕ Δ

/-- Projection onto the complementary simple-root coordinates, with zero central
and active coordinates. -/
def chamberFaceComplementProjection (S : Set Δ) : (Axes → ℂ) →L[ℂ] (Axes → ℂ) := by
  classical
  exact ContinuousLinearMap.pi fun i => match i with
    | Sum.inl _ => 0
    | Sum.inr j => if j ∈ S then 0 else ContinuousLinearMap.proj (Sum.inr j)

/-- The starting point for transport to `z`, with the complementary coordinates
of `z` and the central and active coordinates of `a`. -/
def chamberFaceTransportBase (S : Set Δ) (a : Axes → ℝ) (z : Axes → ℂ) : Axes → ℂ :=
  let L : (Axes → ℂ) →L[ℂ] (Axes → ℂ) := P.chamberFaceComplementProjection S
  L z + (realCoordinateInclusion a - L (realCoordinateInclusion a))

@[simp]
theorem chamberFaceTransportBase_inl (S : Set Δ) (a : Axes → ℝ) (z : Axes → ℂ) (i : C) :
    P.chamberFaceTransportBase S a z (Sum.inl i) = (a (Sum.inl i) : ℂ) := by
  simp [chamberFaceTransportBase, chamberFaceComplementProjection]

theorem chamberFaceTransportBase_apply_active {S : Set Δ} (a : Axes → ℝ) (z : Axes → ℂ)
    {j : Δ} (hj : j ∈ S) :
    P.chamberFaceTransportBase S a z (Sum.inr j) = (a (Sum.inr j) : ℂ) := by
  simp [chamberFaceTransportBase, chamberFaceComplementProjection, hj]

theorem chamberFaceTransportBase_apply_compl {S : Set Δ} (a : Axes → ℝ) (z : Axes → ℂ)
    {j : Δ} (hj : j ∉ S) : P.chamberFaceTransportBase S a z (Sum.inr j) = z (Sum.inr j) := by
  simp [chamberFaceTransportBase, chamberFaceComplementProjection, hj]

variable [Fintype C]

theorem differentiable_chamberFaceTransportBase (S : Set Δ) (a : Axes → ℝ) :
    Differentiable ℂ (P.chamberFaceTransportBase S a) :=
  (P.chamberFaceComplementProjection S : (Axes → ℂ) →L[ℂ] (Axes → ℂ)).differentiable.add
    (differentiable_const _)

/-- The regular part of the face tube whose varying base points are within the
ball of radius `r` at the real point `a`. -/
def chamberFaceTransportDomain (S : Set Δ) (a : Axes → ℝ) (r : ℝ) : Set (Axes → ℂ) :=
  (fun z j => z (Sum.inr j)) ⁻¹' P.chamberFaceRegularDomain S ∩
    P.chamberFaceTransportBase S a ⁻¹' Metric.ball (realCoordinateInclusion a) r

theorem isOpen_chamberFaceTransportDomain (S : Set Δ) (a : Axes → ℝ) (r : ℝ) :
    IsOpen (P.chamberFaceTransportDomain S a r) :=
  ((P.isOpen_chamberFaceRegularDomain S).preimage
    (continuous_pi fun j => continuous_apply (Sum.inr j))).inter
      (Metric.isOpen_ball.preimage (P.differentiable_chamberFaceTransportBase S a).continuous)

theorem affineBasePathPoint_mem_chamberFaceTransportDomain
    {S : Set Δ} {a : Axes → ℝ} {r : ℝ}
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    {z : Axes → ℂ} (hz : z ∈ P.chamberFaceTransportDomain S a r) (t : I) :
    affineBasePathPoint (P.chamberFaceComplementProjection S)
      (realCoordinateInclusion a - P.chamberFaceComplementProjection S (realCoordinateInclusion a))
      z (t : ℝ) ∈ P.chamberFaceTransportDomain S a r := by
  let L : (Axes → ℂ) →L[ℂ] (Axes → ℂ) := P.chamberFaceComplementProjection S
  let a₀ := realCoordinateInclusion a - L (realCoordinateInclusion a)
  let w := affineBasePathPoint L a₀ z (t : ℝ)
  have hcomp (j : Δ) (hj : j ∉ S) : w (Sum.inr j) = z (Sum.inr j) := by
    change (↑(t : ℝ) : ℂ) * (z (Sum.inr j) - P.chamberFaceTransportBase S a z (Sum.inr j)) +
      P.chamberFaceTransportBase S a z (Sum.inr j) = _
    rw [P.chamberFaceTransportBase_apply_compl a z hj, sub_self, mul_zero, zero_add]
  have hactive (j : Δ) (hj : j ∈ S) : (w (Sum.inr j)).re < -P.chamberFaceDepth := by
    change ((↑(t : ℝ) : ℂ) * (z (Sum.inr j) - P.chamberFaceTransportBase S a z (Sum.inr j)) +
      P.chamberFaceTransportBase S a z (Sum.inr j)).re < _
    rw [P.chamberFaceTransportBase_apply_active a z hj]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, zero_mul, sub_zero]
    have h := (convex_Iio (-P.chamberFaceDepth)).lineMap_mem
      (show a (Sum.inr j) ∈ Iio _ from ha j hj)
      (show (z (Sum.inr j)).re ∈ Iio _ from hz.1.1.1 j hj) t.property
    rw [AffineMap.lineMap_apply_module'] at h
    exact h
  have hw : (fun j => w (Sum.inr j)) ∈ P.chamberFaceTube S :=
    ⟨hactive, fun j hj => by
      change (w (Sum.inr j)).re < 1
      rw [hcomp j hj]
      exact hz.1.1.2 j hj⟩
  have hbase : P.chamberFaceTransportBase S a w = P.chamberFaceTransportBase S a z := by
    funext i
    cases i with
    | inl i => simp
    | inr j =>
      by_cases hj : j ∈ S
      · rw [P.chamberFaceTransportBase_apply_active a w hj,
          P.chamberFaceTransportBase_apply_active a z hj]
      · rw [P.chamberFaceTransportBase_apply_compl a w hj,
          P.chamberFaceTransportBase_apply_compl a z hj, hcomp j hj]
  refine ⟨P.mem_chamberFaceRegularDomain_of_eq_on_compl hz.1 hw (fun j hj => (hcomp j hj).symm), ?_⟩
  change P.chamberFaceTransportBase S a w ∈ Metric.ball (realCoordinateInclusion a) r
  rw [hbase]
  exact hz.2

variable {E : Type (max u w)} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- A real solution on the open chamber agrees with holomorphic transport from
a germ along the regular face tube. The starting points stay in the germ ball. -/
theorem exists_differentiableOn_chamberFaceTransport
    {S : Set Δ} {a : Axes → ℝ} {r : ℝ}
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    {A : Axes → (Δ → ℂ) → E →L[ℂ] E}
    (hA : ∀ i, DifferentiableOn ℂ (A i) P.radialRootRegularDomain)
    {f : (Axes → ℝ) → E} (hf : Differentiable ℝ f)
    (hODE : ∀ x : Axes → ℝ, (∀ j : Δ, x (Sum.inr j) < 0) → ∀ v : Axes → ℝ,
      fderiv ℝ f x v =
        ∑ i, v i • A i (fun j => (Real.exp (x (Sum.inr j)) : ℂ)) (f x))
    {g : (Axes → ℂ) → E}
    (hg : DifferentiableOn ℂ g (Metric.ball (realCoordinateInclusion a) r))
    (hgf : ∀ x : Axes → ℝ, realCoordinateInclusion x ∈
      Metric.ball (realCoordinateInclusion a) r → g (realCoordinateInclusion x) = f x) :
    ∃ F : (Axes → ℂ) → E, DifferentiableOn ℂ F (P.chamberFaceTransportDomain S a r) ∧
      ∀ x : Axes → ℝ, realCoordinateInclusion x ∈ P.chamberFaceTransportDomain S a r →
        (∀ j : Δ, x (Sum.inr j) < 0) → F (realCoordinateInclusion x) = f x := by
  let U := P.chamberFaceTransportDomain S a r
  let L : (Axes → ℂ) →L[ℂ] (Axes → ℂ) := P.chamberFaceComplementProjection S
  let a₀ := realCoordinateInclusion a - L (realCoordinateInclusion a)
  let Z (z : Axes → ℂ) : Δ → ℂ := fun j => Complex.exp (z (Sum.inr j))
  let B (i : Axes) := A i ∘ Z
  have hU : IsOpen U := P.isOpen_chamberFaceTransportDomain S a r
  have hZ : Differentiable ℂ Z := differentiable_pi.mpr fun j =>
    Complex.differentiable_exp.comp
      (ContinuousLinearMap.proj (Sum.inr j) : (Axes → ℂ) →L[ℂ] ℂ).differentiable
  have hZU : MapsTo Z U P.radialRootRegularDomain := fun _ hz => hz.1.2
  have hB (i : Axes) : AnalyticOnNhd ℂ (B i) U :=
    SeveralComplex.analyticOnNhd_of_differentiableOn hU ((hA i).comp hZ.differentiableOn hZU)
  have hseg (z : Axes → ℂ) (hz : z ∈ U) (t : I) :
      affineBasePathPoint L a₀ z (t : ℝ) ∈ U :=
    P.affineBasePathPoint_mem_chamberFaceTransportDomain ha hz t
  let D := affineBaseSystemPath L a₀ hseg (fun i => (hB i).continuousOn)
  let F (z : Axes → ℂ) := linearPathSolution (D z) (g (P.chamberFaceTransportBase S a z)) 1
  refine ⟨F, differentiableOn_linearPathSolution_endpoint
    (differentiableOn_affineBaseSystemPath L a₀ hU hseg hB) ?_, ?_⟩
  · exact hg.comp (P.differentiable_chamberFaceTransportBase S a).differentiableOn
      (fun _ hz => hz.2)
  · intro x hx hxneg
    let b : Axes → ℝ := fun i => (P.chamberFaceTransportBase S a (realCoordinateInclusion x) i).re
    have hb : realCoordinateInclusion b = P.chamberFaceTransportBase S a (realCoordinateInclusion x) := by
      funext i
      simp only [realCoordinateInclusion_apply, b]
      cases i with
      | inl i => simp
      | inr j =>
        by_cases hj : j ∈ S
        · rw [P.chamberFaceTransportBase_apply_active a _ hj, Complex.ofReal_re]
        · rw [P.chamberFaceTransportBase_apply_compl a _ hj, realCoordinateInclusion_apply,
            Complex.ofReal_re]
    have hinit := hgf b (by rw [hb]; exact hx.2)
    let s (t : ℝ) := t • (x - b) + b
    have hs (t : ℝ) :
        realCoordinateInclusion (s t) = affineBasePathPoint L a₀ (realCoordinateInclusion x) t := by
      change realCoordinateInclusion (t • (x - b) + b) = _
      rw [map_add, map_smul, map_sub, hb]
      rfl
    have hneg (t : ℝ) (ht : t ∈ Icc 0 1) (j : Δ) : s t (Sum.inr j) < 0 := by
      by_cases hj : j ∈ S
      · have htU := hseg _ hx ⟨t, ht⟩
        rw [← hs t] at htU
        have h := htU.1.1.1 j hj
        simp only [realCoordinateInclusion_apply, Complex.ofReal_re] at h
        exact h.trans (neg_lt_zero.mpr P.chamberFaceDepth_pos)
      · have hbj : x (Sum.inr j) = b (Sum.inr j) := by
          simp [b, P.chamberFaceTransportBase_apply_compl a _ hj]
        simpa [s, ← hbj] using hxneg j
    have hder (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivAt (fun t => f (s t)) (D (realCoordinateInclusion x) ⟨t, ht⟩ (f (s t))) t := by
      have hline : HasDerivAt s (x - b) t := by
        simpa [s] using ((hasDerivAt_id t).smul_const (x - b)).add_const b
      have h := (hf (s t)).hasFDerivAt.comp_hasDerivAt t hline
      rw [hODE (s t) (hneg t ht)] at h
      have hd : D (realCoordinateInclusion x) ⟨t, ht⟩ (f (s t)) =
          ∑ i, (x - b) i • A i (fun j => (Real.exp (s t (Sum.inr j)) : ℂ)) (f (s t)) := by
        dsimp only [D]
        have hbase : L (realCoordinateInclusion x) + a₀ = realCoordinateInclusion b := hb.symm
        rw [affineBaseSystemPath_apply L a₀ hseg _ hx, ← hs t, hbase, _root_.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        change ((↑(x i) - ↑(b i) : ℂ) • B i (realCoordinateInclusion (s t)) (f (s t))) = _
        simp only [← Complex.ofReal_sub, B, Function.comp_apply, Z,
          realCoordinateInclusion_apply, ← Complex.ofReal_exp, Pi.sub_apply]
        exact algebraMap_smul ℂ (x i - b i) _
      rw [hd]
      exact h
    have hsolve := linearPathSolution_apply_eq_of_hasDerivAt
      (D (realCoordinateInclusion x)) (fun t => f (s t)) hder 1
    change linearPathSolution (D (realCoordinateInclusion x))
      (g (P.chamberFaceTransportBase S a (realCoordinateInclusion x))) 1 = f x
    rw [← hb, hinit]
    simpa [s] using hsolve

end Langlands.RealReductive.ParabolicPair
