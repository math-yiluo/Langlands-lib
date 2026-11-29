import Langlands.Global.EisensteinContinuationNormalization
import Langlands.Automorphic.GroupSchemeUniformGrowthEvaluation
import Langlands.Automorphic.GroupSchemeUniformGrowthJointEvaluation
import Langlands.Automorphic.GroupSchemeUniformGrowthRemovableSingularity
import Langlands.Automorphic.GroupSchemeUniformGrowthFrechetInclusion

/-! # Uniform growth of holomorphic combinations of continued sections -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter Metric Set
open scoped CategoryTheory.MonObj Manifold Topology

set_option autoImplicit false

namespace Langlands.Global.EisensteinJet

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (hN : 0 < N) (hrho : IsClosedSubgroup rho)

local notation "Growth[" R "," L "]" =>
  UniformGrowthFrechetSpace F G rho hsmooth hcalc hN hrho R L
local notation "Y" => AdelicGroupPoints F G → ℂ
local notation "value[" R "," L "]" =>
  UniformGrowthFrechetSpace.toFun F G rho hsmooth hcalc hN hrho R L

variable {X : Type*} [NormedAddCommGroup X] {k : ℕ}

/-- A holomorphic combination of sections with local Fréchet meromorphic presentations
has a continuous Fréchet lift near every point of its scalar holomorphy domain. -/
theorem exists_localGrowthLift_of_holomorphicCombination [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (f : Fin k → X → Y) (b : Fin k → X → ℂ) (Φ : X → Y)
    {O U : Set X} (hO : IsOpen O) (hU : Dense U)
    (hb : ∀ j, DifferentiableOn ℂ (b j) O)
    (hΦ : ∀ y, DifferentiableOn ℂ (fun t => Φ t y) O)
    (hEq : ∀ t ∈ O ∩ U, Φ t = continuedLinearCombination f t (fun j => b j t))
    (z : X) (hz : z ∈ O)
    (hlocal : ∀ j, ∃ B : TopologicalSpace.Opens X, z ∈ B ∧
      ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
        IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
        ∃ (v : B → Growth[R, L]) (D : Set B),
          IsMeromorphicOn 𝓘(ℂ, X) v D ∧ ∀ t ∈ D, value[R, L] (v t) = f j t.val) :
    ∃ (W : Set X) (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen W ∧ z ∈ W ∧ W ⊆ O ∧ IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ v : X → Growth[R, L], ContinuousOn v W ∧ ∀ t ∈ W, value[R, L] (v t) = Φ t := by
  classical
  choose B hzB R L hL v D hv hvF using hlocal
  obtain ⟨r, hr, S, M, hMo, a, J, V, ha, hJ, hVo, _, hcl, hV⟩ :=
    exists_common_normalization_of_meromorphic F G rho hsmooth hcalc hN hrho
      z B hzB R L hL v D hv f hvF
  let W := ball z r ∩ O
  have hWo : IsOpen W := isOpen_ball.inter hO
  have hzW : z ∈ W := ⟨mem_ball_self hr, hz⟩
  let num (t : X) := J t (fun j => b j t)
  have hnum (test : Growth[S, M] →L[ℂ] ℂ) :
      DifferentiableOn ℂ (fun t => test (num t)) W := by
    have hsum (t : X) : ∑ j, b j t • (Pi.single j 1 : Fin k → ℂ) = (fun j => b j t) := by
      ext j
      simp [Pi.single_apply]
    have htest : (fun t => test (num t)) =
        fun t => ∑ j, b j t * test (J t (Pi.single j 1)) := by
      funext t
      unfold num
      rw [← hsum t]
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [htest]
    exact DifferentiableOn.fun_sum fun j _ =>
      ((hb j).mono inter_subset_right).fun_mul ((hJ _ test).mono inter_subset_left)
  have hclVU : closure V ⊆ closure (V ∩ U) :=
    closure_minimal (fun t ht => hVo.inter_closure ⟨ht, hU t⟩) isClosed_closure
  have heq : ∀ t ∈ W, ∀ y, value[S, M] (num t) y = a t * Φ t y := by
    intro t ht y
    have hLeft : ContinuousOn (fun s => value[S, M] (num s) y) W :=
      (hnum (UniformGrowthFrechetSpace.evaluation F G rho hsmooth hcalc hN hrho S M y)).continuousOn
    have hRight := ((ha.mono (inter_subset_left : W ⊆ ball z r)).fun_mul
      ((hΦ y).mono (inter_subset_right : W ⊆ O))).continuousOn
    refine EqOn.of_subset_closure ?_ hLeft hRight inter_subset_left
      (fun s hs => hWo.inter_closure ⟨hs, hclVU (hcl hs.1)⟩) ht
    intro s hs
    have h := congrFun ((hV s hs.2.1).2.2 (fun j => b j s)) y
    rw [← hEq s ⟨hs.1.2, hs.2.2⟩, Pi.smul_apply, smul_eq_mul] at h
    exact h
  have hane : ¬ a =ᶠ[𝓝 z] 0 := by
    intro ha0
    obtain ⟨t, ht0, htV⟩ := mem_closure_iff_nhds.mp (hcl hzW.1) _ ha0
    exact (hV t htV).2.1 ht0
  obtain ⟨W', hW'W, hW'o, hzW', w, hw, hwΦ⟩ :=
    UniformGrowthFrechetSpace.exists_weaklyHolomorphic_of_mul_eq_eval F G rho hsmooth hcalc hN
      hrho S M hMo hWo hzW (ha.mono inter_subset_left) hane hnum
      (fun y => (hΦ y).mono inter_subset_right) heq
  exact ⟨W', S, M, hW'o, hzW', hW'W.trans inter_subset_right, hMo, w,
    UniformGrowthFrechetSpace.continuousOn_of_differentiableOn_dual F G rho hsmooth hcalc hN hrho
      S M hW'o hw, hwΦ⟩

/-- Local continuous lifts can be taken in one uniform-growth space on a compact set. -/
theorem exists_compactGrowthLift_of_local (Φ : X → Y) {C : Set X} (hC : IsCompact C)
    (hlocal : ∀ z ∈ C, ∃ (W : Set X) (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen W ∧ z ∈ W ∧ IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ v : X → Growth[R, L], ContinuousOn v W ∧ ∀ t ∈ W, value[R, L] (v t) = Φ t) :
    ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ v : C → Growth[R, L], Continuous v ∧ ∀ t : C, value[R, L] (v t) = Φ t := by
  classical
  choose W R L hWo hW hL v hv hvΦ using fun z : C => hlocal z z.property
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover W hWo (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hW _⟩)
  have hcover (x : C) : ∃ i : t, (x : X) ∈ W i.val := by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht x.property)
    exact ⟨⟨i, hi⟩, hx⟩
  let M := ⨅ i : t, L i.val
  have hMo : IsOpen (M : Set (FiniteAdelicGroupPoints F G)) := by
    simpa only [M, Subgroup.coe_iInf] using isOpen_iInter_of_finite (fun i : t => hL i.val)
  obtain ⟨S, hS⟩ := (finite_range (fun i : t => R i.val)).bddAbove
  let incl (i : t) : Growth[R i.val, L i.val] →L[ℂ] Growth[S, M] :=
    UniformGrowthFrechetSpace.inclusion F G rho hsmooth hcalc hN hrho
      (hS (mem_range_self i)) (iInf_le (fun j : t => L j.val) i)
  have hincl (i : t) (x : X) (hx : x ∈ W i.val) :
      value[S, M] (incl i (v i.val x)) = Φ x :=
    (UniformGrowthFrechetSpace.toFun_inclusion F G rho hsmooth hcalc hN hrho _ _ _).trans
      (hvΦ i.val x hx)
  choose i hi using hcover
  let w (x : C) : Growth[S, M] := incl (i x) (v (i x).val x)
  have hw (x : C) : value[S, M] (w x) = Φ x := hincl (i x) x (hi x)
  refine ⟨S, M, hMo, w, continuous_iff_continuousAt.mpr fun x => ?_, hw⟩
  let V : Set C := Subtype.val ⁻¹' W (i x).val
  have hV : V ∈ 𝓝 x := ((hWo (i x).val).preimage continuous_subtype_val).mem_nhds (hi x)
  have hlocalC : ContinuousOn (fun y : C => incl (i x) (v (i x).val y)) V :=
    (incl (i x)).continuous.comp_continuousOn
      ((hv (i x).val).comp continuous_subtype_val.continuousOn fun _ hy => hy)
  refine (hlocalC.continuousAt hV).congr_of_eventuallyEq ?_
  filter_upwards [hV] with y hy
  exact toFun_injective F G rho hsmooth hcalc hN hrho S M
    ((hw y).trans (hincl (i x) y hy).symm)

/-- The compact restriction of a scalar-holomorphic combination has a continuous lift
with one growth exponent and one open finite level. -/
def CompactHolomorphicCombinationGrowthStatement [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (f : Fin k → X → Y) (b : Fin k → X → ℂ) (Φ : X → Y) (O U C : Set X) : Prop :=
  IsOpen O → Dense U → IsCompact C → C ⊆ O →
  (∀ j, DifferentiableOn ℂ (b j) O) →
  (∀ y, DifferentiableOn ℂ (fun t => Φ t y) O) →
  (∀ t ∈ O ∩ U, Φ t = continuedLinearCombination f t (fun j => b j t)) →
  (∀ z ∈ C, ∀ j, ∃ B : TopologicalSpace.Opens X, z ∈ B ∧
    ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
      IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
      ∃ (v : B → Growth[R, L]) (D : Set B),
        IsMeromorphicOn 𝓘(ℂ, X) v D ∧ ∀ t ∈ D, value[R, L] (v t) = f j t.val) →
  ∃ (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G)),
    IsOpen (L : Set (FiniteAdelicGroupPoints F G)) ∧
    ∃ v : C → Growth[R, L], Continuous v ∧ ∀ t : C, value[R, L] (v t) = Φ t

theorem compactHolomorphicCombinationGrowth [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (f : Fin k → X → Y) (b : Fin k → X → ℂ) (Φ : X → Y) (O U C : Set X) :
    CompactHolomorphicCombinationGrowthStatement F G rho hsmooth hcalc hN hrho f b Φ O U C := by
  intro hO hU hC hCO hb hΦ hEq hlocal
  refine exists_compactGrowthLift_of_local F G rho hsmooth hcalc hN hrho Φ hC fun z hz => ?_
  obtain ⟨W, R, L, hWo, hzW, _, hLo, v, hv, hvΦ⟩ :=
    exists_localGrowthLift_of_holomorphicCombination F G rho hsmooth hcalc hN hrho
      f b Φ hO hU hb hΦ hEq z (hCO hz) (hlocal z hz)
  exact ⟨W, R, L, hWo, hzW, hLo, v, hv, hvΦ⟩

end Langlands.Global.EisensteinJet
