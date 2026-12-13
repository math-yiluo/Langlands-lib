import Langlands.Representation.RealReductive.PolynomialLieTangentStatement
import Langlands.Representation.RealReductive.PolynomialFunctionsAnalytic
import Langlands.Representation.RealReductive.SplitComponentIntegralWeights
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Exponential

open Langlands.LinearLieGroup NormedSpace Set
noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open private mem_lieAlgebra_of_expUnit_mem_hull from
  Langlands.Representation.RealReductive.SplitComponentIntegralWeights

universe u v

namespace PolynomialTangent

private theorem polynomialFG (A : Type u) [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] : (polynomialFunctions A).FG := by
  classical
  let b := Module.finBasis ℝ A
  let c := fun i => (b.coord i : A → ℝ)
  refine Subalgebra.fg_def.mpr ⟨range c, finite_range _, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact dual_mem_polynomialFunctions _
  · apply Algebra.adjoin_le
    rintro _ ⟨l, rfl⟩
    have he : (l : A → ℝ) = ∑ i, l (b i) • c i := by
      funext x
      simp only [c, Finset.sum_apply, Pi.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
      conv_lhs => rw [← b.sum_repr x]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    change (l : A → ℝ) ∈ Algebra.adjoin ℝ (range c)
    rw [he]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _
      (Algebra.subset_adjoin (Set.mem_range_self (f := c) i)) _

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

local instance (priority := low) : NormedRing A := moduleNormedRing A
local instance (priority := low) : NormedAlgebra ℝ A := moduleNormedAlgebra A
local instance (priority := low) : CompleteSpace A := moduleNormedRing_completeSpace A

private theorem diff {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (y : A) :
    HasFDerivAt p (fderiv ℝ p y) y :=
  ((analyticOnNhd_comp_of_mem_polynomialFunctions (s := univ) analyticOnNhd_id hp
    y (mem_univ _)).differentiableAt).hasFDerivAt

private theorem translate (a : A) {p : A → ℝ} (hp : p ∈ polynomialFunctions A) :
    (fun y => p (a * y)) ∈ polynomialFunctions A := by
  induction hp using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨l, rfl⟩ := hl
    exact dual_mem_polynomialFunctions (l.comp (LinearMap.mulLeft ℝ a))
  | algebraMap c => exact const_mem_polynomialFunctions c
  | add _ _ _ _ h k => exact Subalgebra.add_mem _ h k
  | mul _ _ _ _ h k => exact Subalgebra.mul_mem _ h k

private theorem along (X : A) {p : A → ℝ} (hp : p ∈ polynomialFunctions A) :
    (fun y => fderiv ℝ p y (y * X)) ∈ polynomialFunctions A := by
  induction hp using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨l, rfl⟩ := hl
    have he : (fun y => fderiv ℝ l y (y * X)) = l.comp (LinearMap.mulRight ℝ X) := by
      funext y
      rw [show fderiv ℝ l y = l.toContinuousLinearMap from
        l.toContinuousLinearMap.hasFDerivAt.fderiv]
      rfl
    rw [he]
    exact dual_mem_polynomialFunctions _
  | algebraMap c =>
    change (fun y => fderiv ℝ (fun _ : A => c) y (y * X)) ∈ _
    simp only [fderiv_const_apply, zero_apply]
    exact const_mem_polynomialFunctions 0
  | add p q hp hq h k =>
    simp only [fun y => ((diff hp y).add (diff hq y)).fderiv, add_apply]
    exact Subalgebra.add_mem _ h k
  | mul p q hp hq h k =>
    simp only [fun y => ((diff hp y).mul (diff hq y)).fderiv, add_apply,
      smul_apply, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hp k) (Subalgebra.mul_mem _ hq h)

private theorem along_vanish (g : G) (v : A)
    (hv : ∀ p ∈ polynomialFunctions A, (∀ h : G, p (R.toUnits h) = 0) →
      fderiv ℝ p (R.toUnits g : A) v = 0)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (hz : ∀ h : G, p (R.toUnits h) = 0)
    (h : G) : fderiv ℝ p (R.toUnits h : A)
      ((R.toUnits h : A) * (((R.toUnits g)⁻¹ : Aˣ).val * v)) = 0 := by
  let a := (R.toUnits (h * g⁻¹) : A)
  have he : a * (R.toUnits g : A) = (R.toUnits h : A) := by
    change (↑(R.toUnits (h * g⁻¹) * R.toUnits g) : A) = _
    rw [← map_mul, inv_mul_cancel_right]
  have hh := hv _ (translate a hp) (fun k => by
    simpa only [a, map_mul, Units.val_mul]
      using hz (h * g⁻¹ * k))
  let L := (LinearMap.mulLeft ℝ a).toContinuousLinearMap
  have hd := (diff hp (L (R.toUnits g : A))).comp (R.toUnits g : A) L.hasFDerivAt
  change fderiv ℝ (p ∘ L) (R.toUnits g : A) v = 0 at hh
  rw [hd.fderiv] at hh
  change fderiv ℝ p (a * (R.toUnits g : A)) (a * v) = 0 at hh
  rw [he] at hh
  simpa only [a, map_mul, map_inv, Units.val_mul, mul_assoc] using hh

private theorem exp_vanish (X : A)
    (hX : ∀ p ∈ polynomialFunctions A, (∀ h : G, p (R.toUnits h) = 0) →
      ∀ h : G, fderiv ℝ p (R.toUnits h : A) ((R.toUnits h : A) * X) = 0)
    (p : A → ℝ) (hp : p ∈ polynomialFunctions A) (hz : ∀ h : G, p (R.toUnits h) = 0) :
    (fun t : ℝ => p (exp (t • X))) = 0 := by
  have han : AnalyticOnNhd ℝ (fun t : ℝ => exp (t • X)) univ := by
    intro t _
    have hl : AnalyticAt ℝ (fun z : ℝ => z • X) t := analyticAt_id.smul analyticAt_const
    exact (exp_analytic (𝕂 := ℝ) (t • X)).comp (f := fun z : ℝ => z • X) hl
  have ha := analyticOnNhd_comp_of_mem_polynomialFunctions han hp
  apply (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
    (fun t => ha t (mem_univ t))).mp
  apply top_unique
  refine ENat.forall_natCast_le_iff_le.mp fun n _ =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0 (mem_univ _))).mpr ?_
  intro i hi
  clear hi
  clear ha
  induction i generalizing p with
  | zero => simpa using hz 1
  | succ i ih =>
    have he : deriv (fun t : ℝ => p (exp (t • X))) =
        fun t : ℝ => fderiv ℝ p (exp (t • X)) (exp (t • X) * X) := by
      funext t
      exact ((diff hp _).comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)).deriv
    rw [iteratedDeriv_succ', he]
    exact ih _ (along X hp) (hX p hp hz)

private theorem of_lie (g : G) (X : A) (hX : X ∈ R.lieAlgebra)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (hz : ∀ h : G, p (R.toUnits h) = 0) :
    fderiv ℝ p (R.toUnits g : A) ((R.toUnits g : A) * X) = 0 := by
  have he : (p ∘ fun t : ℝ => (R.toUnits g : A) * exp (t • X)) = 0 := by
    funext t
    obtain ⟨h, hh⟩ := R.mem_lieAlgebra.mp hX t
    simpa only [Function.comp_apply, Pi.zero_apply, map_mul, Units.val_mul, hh] using hz (g * h)
  have hd := ((diff hp _).comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_exp_smul_const X (0 : ℝ)).const_mul (R.toUnits g : A))).deriv
  rw [he] at hd
  simpa using hd.symm

private def vanishing : Ideal (polynomialFunctions A) where
  carrier := {p | ∀ h : G, p.val (R.toUnits h) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro p q hp hq h
    change p.val _ + q.val _ = 0
    rw [hp, hq, add_zero]
  smul_mem' := by
    intro p q hq h
    change p.val _ * q.val _ = 0
    rw [hq, mul_zero]

private theorem span_diff (s : Finset (polynomialFunctions A))
    (hs : Submodule.span (polynomialFunctions A) (s : Set (polynomialFunctions A)) = vanishing R)
    (g : G) (v : A) (hv : ∀ p ∈ s, fderiv ℝ p.val (R.toUnits g : A) v = 0)
    (p : A → ℝ) (hp : p ∈ polynomialFunctions A) (hz : ∀ h : G, p (R.toUnits h) = 0) :
    fderiv ℝ p (R.toUnits g : A) v = 0 := by
  let x := (R.toUnits g : A)
  have hmem : (⟨p,hp⟩ : polynomialFunctions A) ∈
      Submodule.span (polynomialFunctions A) (s : Set (polynomialFunctions A)) := by
    rw [hs]
    exact hz
  refine Submodule.span_induction (p := fun q _ => fderiv ℝ q.val x v = 0)
    hv ?_ ?_ ?_ hmem
  · change fderiv ℝ (0 : A → ℝ) x v = 0
    simp
  · intro a b _ _ ha hb
    change fderiv ℝ (a.val + b.val) x v = 0
    rw [((diff a.property x).add (diff b.property x)).fderiv, add_apply, ha, hb, add_zero]
  · intro a b hb h
    rw [hs] at hb
    have hb' : b.val x = 0 := hb g
    change fderiv ℝ (a.val * b.val) x v = 0
    rw [((diff a.property x).mul (diff b.property x)).fderiv, add_apply, smul_apply,
      smul_apply, h, hb', smul_zero, zero_smul, add_zero]

end PolynomialTangent

open PolynomialTangent

/-- The differentials of generators of the vanishing ideal of the matrix image
cut out the left translates of the Lie algebra. -/
theorem polynomialLieTangent
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : PolynomialLieTangentStatement R := by
  classical
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := moduleNormedRing_completeSpace A
  have := isNoetherianRing_of_fg (polynomialFG A)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (vanishing R)
  have hsub : ∀ p ∈ s, p ∈ vanishing R := by
    intro p hp
    rw [← hs]
    exact Submodule.subset_span hp
  refine ⟨s.image Subtype.val, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  · intro g p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact hsub q hq g
  · intro g v
    constructor
    · intro hv
      have hall := span_diff R s hs g v (fun p hp => hv p.val (Finset.mem_image_of_mem _ hp))
      apply mem_lieAlgebra_of_expUnit_mem_hull R
      intro t
      apply (R.mem_hull _).mpr
      intro p hp
      exact congrFun (exp_vanish R _ (fun _ h z => along_vanish R g v hall h z)
        p (R.equations_le hp) (fun h =>
          (R.mem_hull _).mp (R.range_le ⟨h, rfl⟩) p hp)) t
    · intro hv p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using of_lie R g _ hv q.property (hsub q hq)

end Langlands.RealReductive
