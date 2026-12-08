import Langlands.Algebra.ComplexMatrixExponentialGeneration
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Langlands.Group.ComplexUnitZariskiClosure
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Inner type for groups with connected real points -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.ComplexUnitZariskiClosure
open MvPolynomial NormedSpace Set
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section Complexification

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

local notation "B" => ℂ ⊗[ℝ] A
local notation "b₀" => Module.finBasis ℝ A
local notation "b" => Module.Basis.baseChange ℂ (Module.finBasis ℝ A)
local notation "ι" => Fin (Module.finrank ℝ A)
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)

private local instance : NormedRing B :=
  letI := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  NormedRing.induced B _ (Algebra.leftMulMatrix b) (Algebra.leftMulMatrix_injective _)

private local instance : NormedAlgebra ℂ B :=
  letI := Matrix.linftyOpNormedRing (n := ι) (α := ℂ)
  letI := Matrix.linftyOpNormedAlgebra (R := ℂ) (n := ι) (α := ℂ)
  { (inferInstance : Algebra ℂ B) with
    norm_smul_le := fun c x => by
      show ‖Algebra.leftMulMatrix b (c • x)‖ ≤ ‖c‖ * ‖Algebra.leftMulMatrix b x‖
      rw [map_smul]
      exact norm_smul_le c _ }

private local instance : NormedAlgebra ℝ B :=
  { (inferInstance : Algebra ℝ B) with
    norm_smul_le := fun r x => by
      rw [← algebraMap_smul ℂ r x]
      simpa only [norm_algebraMap'] using norm_smul_le (algebraMap ℝ ℂ r) x }
private local instance : NormedSpace ℝ B :=
  { (inferInstance : Module ℝ B) with
    norm_smul_le := fun r x => by
      rw [← algebraMap_smul ℂ r x]
      simpa only [norm_algebraMap'] using norm_smul_le (algebraMap ℝ ℂ r) x }

private local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
private local instance : CompleteSpace B := FiniteDimensional.complete ℂ B

private theorem complexCoordinate_real (x : A) (i : ι) :
    (b).equivFun (j x) i = ((b₀).equivFun x i : ℂ) := by
  simp [Algebra.TensorProduct.includeRight_apply, Module.Basis.equivFun_apply,
    Algebra.smul_def]

private theorem includeRight_injective : Function.Injective (j : A → B) := by
  intro x y h
  apply (b₀).equivFun.injective
  funext i
  exact Complex.ofReal_injective
    ((complexCoordinate_real x i).symm.trans ((congrArg (fun z => (b).equivFun z i) h).trans
      (complexCoordinate_real y i)))

private theorem complexPolynomial_parts (p : MvPolynomial ι ℂ) :
    (fun x : A => (aeval ((b).equivFun (j x)) p).re) ∈ polynomialFunctions A ∧
      (fun x : A => (aeval ((b).equivFun (j x)) p).im) ∈ polynomialFunctions A := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa using And.intro (const_mem_polynomialFunctions (𝔸 := A) c.re)
      (const_mem_polynomialFunctions (𝔸 := A) c.im)
  | add p q hp hq =>
    exact ⟨by simpa only [map_add, Complex.add_re, Pi.add_def] using
        (polynomialFunctions A).add_mem hp.1 hq.1,
      by simpa only [map_add, Complex.add_im, Pi.add_def] using
        (polynomialFunctions A).add_mem hp.2 hq.2⟩
  | mul_X p i hp =>
    have hc := dual_mem_polynomialFunctions ((b₀).coord i)
    exact ⟨by simpa [Pi.mul_def, complexCoordinate_real, Complex.mul_re,
        Module.Basis.equivFun_apply, Module.Basis.coord_apply] using
        (polynomialFunctions A).mul_mem hp.1 hc,
      by simpa [Pi.mul_def, complexCoordinate_real, Complex.mul_im,
        Module.Basis.equivFun_apply, Module.Basis.coord_apply] using
        (polynomialFunctions A).mul_mem hp.2 hc⟩

private theorem polynomialFunction_complexExtension {p : A → ℝ}
    (hp : p ∈ polynomialFunctions A) :
    ∃ q : MvPolynomial ι ℂ, ∀ x : A, aeval ((b).equivFun (j x)) q = (p x : ℂ) := by
  induction hp using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ℓ, rfl⟩ := hf
    refine ⟨∑ i, C (ℓ (b₀ i) : ℂ) * X i, fun x => ?_⟩
    calc
      _ = ∑ i, (((b₀).repr x i * ℓ (b₀ i) : ℝ) : ℂ) := by
        simp [Module.Basis.equivFun_apply, mul_comm]
      _ = (ℓ (∑ i, (b₀).repr x i • b₀ i) : ℂ) := by
        simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum]
      _ = _ := by rw [(b₀).sum_repr]
  | algebraMap c => exact ⟨C (c : ℂ), fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨q, hq⟩ := hf
    obtain ⟨r, hr⟩ := hg
    exact ⟨q + r, fun x => by simp only [map_add, Pi.add_apply, Complex.ofReal_add, hq, hr]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨q, hq⟩ := hf
    obtain ⟨r, hr⟩ := hg
    exact ⟨q * r, fun x => by simp only [map_mul, Pi.mul_apply, Complex.ofReal_mul, hq, hr]⟩

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A

local notation "jˣ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (j : A →ₐ[ℝ] B)))

private theorem map_expUnit_includeRight (x : A) : jˣ (expUnit A x) = expUnit B (j x) := by
  apply Units.ext
  exact map_exp j (j).toLinearMap.continuous_of_finiteDimensional x

private def realComponentImage : Subgroup Bˣ :=
  (Subgroup.connectedComponentOfOne R.hull).map ((jˣ).comp R.hull.subtype)

private def complexHull : Subgroup Bˣ := subgroup b (realComponentImage R)

private theorem complexHull_real (h : R.IsConnectedRealPoints) (u : Aˣ) :
    jˣ u ∈ complexHull R ↔ u ∈ R.hull := by
  classical
  constructor
  · intro hu
    apply (R.mem_hull u).mpr
    intro p hp
    obtain ⟨q, hq⟩ := polynomialFunction_complexExtension (R.equations_le hp)
    have hqJ : q ∈ vanishing b (realComponentImage R) := (mem_vanishing b).mpr (by
      rintro _ ⟨v, hv, rfl⟩
      rw [show (((jˣ).comp R.hull.subtype v : Bˣ) : B) = j (v.val : A) from rfl, hq,
        (R.mem_hull v.val).mp v.property p hp, Complex.ofReal_zero])
    exact Complex.ofReal_eq_zero.mp ((hq (u : A)).symm.trans (hu q hqJ))
  · intro hu p hp
    change aeval ((b).equivFun (j (u : A))) p = 0
    have hvan (v : R.hull) (hv : v ∈ connectedComponent (1 : R.hull)) :
        aeval ((b).equivFun (j (v.val : A))) p = 0 :=
      (mem_vanishing b).mp hp (jˣ v.val) ⟨v, hv, rfl⟩
    obtain ⟨hr, hi⟩ := complexPolynomial_parts p
    apply Complex.ext
    · simpa only [Complex.zero_re] using
        h.2 _ hr (fun v hv => congrArg Complex.re (hvan v hv)) u hu
    · simpa only [Complex.zero_im] using
        h.2 _ hi (fun v hv => congrArg Complex.im (hvan v hv)) u hu

omit [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem analytic_expLine (x : B) :
    AnalyticOnNhd ℂ (fun z : ℂ => exp (z • x)) univ := by
  intro z _
  have h : AnalyticAt ℂ (fun w : ℂ => w • x) z := analyticAt_id.smul analyticAt_const
  exact (exp_analytic (𝕂 := ℂ) (z • x)).comp (f := fun w : ℂ => w • x) h

private theorem connectedSpace_complexHull : ConnectedSpace (complexHull R) := by
  let φ : R.hull →* Bˣ := (jˣ).comp R.hull.subtype
  let S := realComponentImage R
  let E := isExpLieAlgebra_of_isClosed R.hull R.isClosed_hull
  have hS : S = Subgroup.closure (φ '' range E.expG) := by
    change (Subgroup.connectedComponentOfOne R.hull).map φ = _
    rw [← E.closure_range_expG, MonoidHom.map_closure]
  have hpath (u : Bˣ) (hu : u ∈ S) : ∃ f : ℂ → B,
      f 0 = 1 ∧ f 1 = (u : B) ∧ AnalyticOnNhd ℂ f univ ∧
        ∀ t : ℝ, f (t : ℂ) ∈ (Units.val : Bˣ → B) '' S := by
    rw [hS] at hu
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨_, ⟨X, rfl⟩, rfl⟩ := hu
      refine ⟨fun z => exp (z • j (X : A)), by simp, ?_, analytic_expLine _, ?_⟩
      · simpa [φ, E.coe_expG] using (map_exp j (j).toLinearMap.continuous_of_finiteDimensional
          (X : A)).symm
      · intro t
        refine ⟨φ (E.expG (t • X)), ?_, ?_⟩
        · exact ⟨E.expG (t • X), E.closure_range_expG ▸
            Subgroup.subset_closure ⟨t • X, rfl⟩, rfl⟩
        · change j (exp (t • (X : A))) = exp ((t : ℂ) • j (X : A))
          rw [map_exp j (j).toLinearMap.continuous_of_finiteDimensional, map_smul]
          rfl
    | one =>
      exact ⟨fun _ => 1, rfl, rfl, analyticOnNhd_const, fun _ => ⟨1, S.one_mem, rfl⟩⟩
    | mul u v _ _ ihu ihv =>
      obtain ⟨f, hf0, hf1, hf, hfr⟩ := ihu
      obtain ⟨g, hg0, hg1, hg, hgr⟩ := ihv
      refine ⟨fun z => f z * g z, by simp [hf0, hg0], by simp [hf1, hg1], hf.mul hg, ?_⟩
      intro t
      obtain ⟨s, hs, hsf⟩ := hfr t
      obtain ⟨w, hw, hwg⟩ := hgr t
      exact ⟨s * w, S.mul_mem hs hw, congrArg₂ (· * ·) hsf hwg⟩
    | inv u hu ih =>
      obtain ⟨f, hf0, hf1, hf, hfr⟩ := ih
      refine ⟨fun z => (↑u⁻¹ : B) * f (1 - z), by simp [hf1], by simp [hf0], ?_, ?_⟩
      · intro z hz
        exact analyticAt_const.mul ((hf (1 - z) (mem_univ _)).comp
          (analyticAt_const.sub analyticAt_id))
      · intro t
        obtain ⟨s, hs, hsf⟩ := hfr (1 - t)
        refine ⟨u⁻¹ * s, S.mul_mem (S.inv_mem (hS.symm ▸ hu)) hs, ?_⟩
        rw [Units.val_mul, hsf, Complex.ofReal_sub, Complex.ofReal_one]
  apply connectedSpace_subgroup b S
  apply vanishing_isPrime b ⟨1, S.one_mem⟩
  intro u hu v hv
  obtain ⟨f, hf0, hf1, hf, hfr⟩ := hpath (u⁻¹ * v) (S.mul_mem (S.inv_mem hu) hv)
  refine ⟨fun z => (u : B) * f z, by simp [hf0], by simp [hf1, ← Units.val_mul],
    analyticOnNhd_const.mul hf, ?_⟩
  intro t
  obtain ⟨s, hs, hsf⟩ := hfr t
  exact ⟨u * s, S.mul_mem hu hs, congrArg ((u : B) * ·) hsf⟩

private def complexHullLie : Submodule ℝ B :=
  lieSubmodule (complexHull R) (isClosed_subgroup b (realComponentImage R))

private theorem complexHullLie_smul (c : ℂ) {x : B} (hx : x ∈ complexHullLie R) :
    c • x ∈ complexHullLie R := by
  have hexp (z : ℂ) : expUnit B (z • x) ∈ complexHull R := by
    intro p hp
    apply entire_eq_zero_of_eventually_real (analytic_eval b (analytic_expLine x) p) ?_ z
    apply Filter.Eventually.of_forall
    intro t
    rw [show (t : ℂ) • x = t • x from algebraMap_smul ℂ t x]
    exact hx t p hp
  intro t
  rw [← algebraMap_smul ℂ t (c • x), smul_smul]
  exact hexp _

variable (A) in
private def complexConjugation : B →ₐ[ℝ] B :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)

local notation "σ" => complexConjugation A

omit [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem complexCoordinate_conj (x : B) (i : ι) :
    (b).equivFun (σ x) i = star ((b).equivFun x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    simp [complexConjugation, Module.Basis.equivFun_apply, Complex.real_smul]
  | add x y hx hy =>
    simpa only [map_add, Pi.add_apply, star_add] using congrArg₂ (· + ·) hx hy

omit [TopologicalSpace A] [IsModuleTopology ℝ A] in
private theorem eval_map_conj (x : B) (p : MvPolynomial ι ℂ) :
    aeval ((b).equivFun x) (MvPolynomial.map (starRingEnd ℂ) p) =
      star (aeval ((b).equivFun (σ x)) p) := by
  change eval ((b).equivFun x) (MvPolynomial.map (starRingEnd ℂ) p) =
    (starRingEnd ℂ) (eval₂ (RingHom.id ℂ) ((b).equivFun (σ x)) p)
  rw [eval_map, eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext i
  change (b).equivFun x i = star ((b).equivFun (σ x) i)
  rw [complexCoordinate_conj, star_star]

private theorem complexHull_conj {u : Bˣ} (hu : u ∈ complexHull R) :
    Units.map (σ).toMonoidHom u ∈ complexHull R := by
  intro p hp
  have hq : MvPolynomial.map (starRingEnd ℂ) p ∈ vanishing b (realComponentImage R) := by
    apply (mem_vanishing b).mpr
    intro v hv
    have hvp := (mem_vanishing b).mp hp v hv
    rw [eval_map_conj]
    obtain ⟨w, _, rfl⟩ := hv
    have hfix : σ (j (w.val : A)) = j (w.val : A) := by
      simp [complexConjugation, Algebra.TensorProduct.includeRight_apply]
    change star (aeval ((b).equivFun (σ (j (w.val : A)))) p) = 0
    rw [hfix, show aeval ((b).equivFun (j (w.val : A))) p = 0 from hvp, star_zero]
  have h := hu _ hq
  rw [eval_map_conj] at h
  change aeval ((b).equivFun (σ (u : B))) p = 0
  apply star_injective
  simpa only [star_zero] using h

private theorem complexHullLie_conj {x : B} (hx : x ∈ complexHullLie R) :
    σ x ∈ complexHullLie R := by
  intro t
  have h := complexHull_conj R (hx t)
  have he : Units.map (σ).toMonoidHom (expUnit B (t • x)) =
      expUnit B (t • σ x) := by
    apply Units.ext
    let : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B
    change σ (exp (t • x)) = exp (t • σ x)
    rw [map_exp σ (σ).toLinearMap.continuous_of_finiteDimensional, map_smul]
  rwa [he] at h

private def complexLieInclusion : R.complexLieAlgebra →ₗ[ℂ] B :=
  R.lieAlgebra.toSubmodule.subtype.baseChange ℂ

private theorem mem_realLie_of_includeRight (h : R.IsConnectedRealPoints) {x : A}
    (hx : j x ∈ complexHullLie R) : x ∈ R.lieAlgebra := by
  apply R.mem_lieAlgebra.mpr
  intro t
  have ht := hx t
  rw [← map_smul j, ← map_expUnit_includeRight] at ht
  have hm := (complexHull_real R h _).mp ht
  rw [← h.1] at hm
  obtain ⟨g, hg⟩ := hm
  exact ⟨g, congrArg Units.val hg⟩

private theorem exists_complexLie_lift (h : R.IsConnectedRealPoints) {x : B}
    (hx : x ∈ complexHullLie R) : ∃ X : R.complexLieAlgebra, complexLieInclusion R X = x := by
  let u := (b₀).equivFun.symm fun i => ((b).equivFun x i).re
  let v := (b₀).equivFun.symm fun i => ((b).equivFun x i).im
  have hu (i : ι) : (b₀).equivFun u i = ((b).equivFun x i).re :=
    congrFun ((b₀).equivFun.apply_symm_apply _) i
  have hv (i : ι) : (b₀).equivFun v i = ((b).equivFun x i).im :=
    congrFun ((b₀).equivFun.apply_symm_apply _) i
  have hre : j u = ((1 / 2 : ℝ) : ℂ) • (x + σ x) := by
    apply (b).equivFun.injective
    funext i
    simp only [complexCoordinate_real, hu, map_smul, map_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, complexCoordinate_conj]
    apply Complex.ext
    · simp [Complex.mul_re, ← two_mul]
    · simp [Complex.mul_im]
  have him : j v = ((1 / 2 : ℝ) : ℂ) • (Complex.I • (σ x - x)) := by
    apply (b).equivFun.injective
    funext i
    simp only [complexCoordinate_real, hv, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, complexCoordinate_conj]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, ← two_mul]
    · simp [Complex.mul_re, Complex.mul_im]
  have hcx := complexHullLie_conj R hx
  have hu' : u ∈ R.lieAlgebra := mem_realLie_of_includeRight R h (hre ▸
    complexHullLie_smul R _ ((complexHullLie R).add_mem hx hcx))
  have hv' : v ∈ R.lieAlgebra := mem_realLie_of_includeRight R h (him ▸
    complexHullLie_smul R _ (complexHullLie_smul R _ ((complexHullLie R).sub_mem hcx hx)))
  have hsum : j u + Complex.I • j v = x := by
    apply (b).equivFun.injective
    funext i
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      complexCoordinate_real, hu, hv]
    simpa only [mul_comm Complex.I] using Complex.re_add_im ((b).equivFun x i)
  refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨u, hu'⟩ : R.lieAlgebra) +
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (⟨v, hv'⟩ : R.lieAlgebra)), ?_⟩
  rw [map_add, map_smul, complexLieInclusion, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul]
  exact hsum

private theorem complexLieInclusion_injective : Function.Injective (complexLieInclusion R) := by
  let f := R.lieAlgebra.toSubmodule.subtype
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective R.lieAlgebra.toSubmodule.ker_subtype
  have hr' := congrArg (LinearMap.baseChange ℂ) hr
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hr'
  exact Function.LeftInverse.injective (fun X => LinearMap.congr_fun hr' X)

private theorem complexLieInclusion_lie (X Y : R.complexLieAlgebra) :
    complexLieInclusion R ⁅X, Y⁆ =
      complexLieInclusion R X * complexLieInclusion R Y -
        complexLieInclusion R Y * complexLieInclusion R X := by
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    induction Y using TensorProduct.inductionOn with
    | tmul w Y =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, complexLieInclusion,
        LinearMap.baseChange_tmul, Submodule.subtype_apply, LieSubalgebra.coe_bracket,
        LieRing.of_associative_ring_bracket, TensorProduct.tmul_sub,
        Algebra.TensorProduct.tmul_mul_tmul, mul_comm w z]
    | add Y Z hY hZ =>
      rw [LieRing.lie_add, map_add, hY, hZ, map_add, mul_add, add_mul, add_sub_add_comm]
  | add X Z hX hZ =>
    rw [LieRing.add_lie, map_add, hX, hZ, map_add, add_mul, mul_add, add_sub_add_comm]

open scoped Matrix.Norms.Operator Nat in
private theorem conjugation_exp_intertwines (X Y : R.complexLieAlgebra) :
    let u := expUnit B (complexLieInclusion R X)
    (u : B) * complexLieInclusion R Y * (↑u⁻¹ : B) =
      complexLieInclusion R (expAd R.complexLieAlgebra X Y) := by
  let L := R.complexLieAlgebra
  let i := complexLieInclusion R
  let u := expUnit B (i X)
  let c := Module.finBasis ℂ L
  let d : Module.End ℂ B := LinearMap.mulLeft ℂ (i X) - LinearMap.mulRight ℂ (i X)
  let a : Module.End ℂ L := LieAlgebra.ad ℂ L X
  let D := LinearMap.toMatrix b b d
  let E := LinearMap.toMatrix c c a
  let P := LinearMap.toMatrix c b i
  have hcomp : d.comp i = i.comp a := by
    apply LinearMap.ext
    intro Z
    change i X * i Z - i Z * i X = i ⁅X, Z⁆
    exact (complexLieInclusion_lie R X Z).symm
  have hm : D * P = P * E := by
    rw [← LinearMap.toMatrix_comp c b b, ← LinearMap.toMatrix_comp c c b, hcomp]
  have hp (n : ℕ) : D ^ n * P = P * E ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        D ^ (n + 1) * P = D * (D ^ n * P) := by rw [pow_succ', Matrix.mul_assoc]
        _ = (D * P) * E ^ n := by rw [ih, Matrix.mul_assoc]
        _ = P * E ^ (n + 1) := by rw [hm, Matrix.mul_assoc, pow_succ']
  have he : exp D * P = P * exp E := by
    let left := mulRightLinearMap ι ℂ P
    let right := mulLeftLinearMap (Fin (Module.finrank ℂ L)) ℂ P
    have hl := (exp_series_hasSum_exp' (𝕂 := ℂ) D).map
      left.toAddMonoidHom left.continuous_of_finiteDimensional
    have hr := (exp_series_hasSum_exp' (𝕂 := ℂ) E).map
      right.toAddMonoidHom right.continuous_of_finiteDimensional
    change HasSum (fun n : ℕ => ((n !⁻¹ : ℂ) • D ^ n) * P) (exp D * P) at hl
    change HasSum (fun n : ℕ => P * ((n !⁻¹ : ℂ) • E ^ n)) (P * exp E) at hr
    simp only [Matrix.smul_mul, hp] at hl
    simp only [Matrix.mul_smul] at hr
    exact hl.unique hr
  let C := LinearMap.mulLeftRight ℂ (u.val, u.inv)
  have hc : LinearMap.toMatrix b b C = exp D := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      Langlands.Algebra.toMatrix_conjugation_eq_prod_exp b u [i X] (by simp [u])
  have h : C.comp i = i.comp (expAd L X) := by
    apply (LinearMap.toMatrix c b).injective
    rw [LinearMap.toMatrix_comp c b b, LinearMap.toMatrix_comp c c b, hc, toMatrix_expAd]
    exact he
  exact LinearMap.congr_fun h Y

private theorem exists_inner_intertwines (h : R.IsConnectedRealPoints) {u : Bˣ}
    (hu : u ∈ complexHull R) :
    ∃ U ∈ innerAutomorphismGroup R.complexLieAlgebra,
      ∀ Y : R.complexLieAlgebra,
        (u : B) * complexLieInclusion R Y * (↑u⁻¹ : B) =
          complexLieInclusion R ((U : Module.End ℂ R.complexLieAlgebra) Y) := by
  let H := complexHull R
  let E : IsExpLieAlgebra H (complexHullLie R) :=
    isExpLieAlgebra_of_isClosed H (isClosed_subgroup b (realComponentImage R))
  let : ConnectedSpace H := connectedSpace_complexHull R
  let v : H := ⟨u, hu⟩
  have hv : v ∈ Subgroup.closure (range E.expG) := by
    rw [E.closure_range_expG]
    change v ∈ connectedComponent (1 : H)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact mem_univ _
  let L := R.complexLieAlgebra
  let i := complexLieInclusion R
  suffices hgen : ∀ w ∈ Subgroup.closure (range E.expG),
      ∃ U ∈ innerAutomorphismGroup L,
        ∀ Y : L, (w.val : B) * i Y * (↑w.val⁻¹ : B) = i ((U : Module.End ℂ L) Y) from
    hgen v hv
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨x, rfl⟩ := hv
    obtain ⟨X, hX⟩ := exists_complexLie_lift R h x.property
    obtain ⟨U, hU, hval⟩ := exists_mem_innerAutomorphismGroup_val_eq_expAd L X
    refine ⟨U, hU, fun Y => ?_⟩
    change (↑(expUnit B (x : B)) : B) * i Y * (↑(expUnit B (x : B))⁻¹ : B) =
      i ((U : Module.End ℂ L) Y)
    rw [← hX, hval]
    exact conjugation_exp_intertwines R X Y
  | one =>
    refine ⟨1, Subgroup.one_mem _, fun Y => ?_⟩
    change 1 * i Y * 1 = i Y
    rw [one_mul, mul_one]
  | mul v w _ _ hv hw =>
    obtain ⟨U, hU, hv⟩ := hv
    obtain ⟨V, hV, hw⟩ := hw
    refine ⟨U * V, Subgroup.mul_mem _ hU hV, fun Y => ?_⟩
    change ((v.val : B) * (w.val : B)) * i Y * ((↑w.val⁻¹ : B) * (↑v.val⁻¹ : B)) =
      i ((U : Module.End ℂ L) ((V : Module.End ℂ L) Y))
    calc
      _ = (v.val : B) * ((w.val : B) * i Y * (↑w.val⁻¹ : B)) * (↑v.val⁻¹ : B) := by
        simp only [mul_assoc]
      _ = _ := by rw [hw Y, hv]
  | inv v _ hv =>
    obtain ⟨U, hU, hv⟩ := hv
    refine ⟨U⁻¹, Subgroup.inv_mem _ hU, fun Y => ?_⟩
    let Z := (↑U⁻¹ : Module.End ℂ L) Y
    have hUZ : (U : Module.End ℂ L) Z = Y := by
      change (↑(U * U⁻¹) : Module.End ℂ L) Y = Y
      rw [mul_inv_cancel]
      rfl
    have hvZ := hv Z
    rw [hUZ] at hvZ
    change (↑v.val⁻¹ : B) * i Y * (↑v.val⁻¹⁻¹ : B) = i Z
    rw [inv_inv, ← hvZ, ← mul_assoc (↑v.val⁻¹ : B), Units.inv_mul_cancel_left,
      Units.inv_mul_cancel_right]

private theorem complexAdjoint_intertwines (g : G) (Y : R.complexLieAlgebra) :
    let u := jˣ (R.toUnits g)
    (u : B) * complexLieInclusion R Y * (↑u⁻¹ : B) =
      complexLieInclusion R (R.complexAdjoint g Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul z X =>
    rw [R.complexAdjoint_tmul, complexLieInclusion, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul]
    change ((1 : ℂ) ⊗ₜ[ℝ] (R.toUnits g : Aˣ).val) * (z ⊗ₜ[ℝ] (X : A)) *
        ((1 : ℂ) ⊗ₜ[ℝ] (R.toUnits g : Aˣ).inv) =
      z ⊗ₜ[ℝ] (R.adjoint g X : A)
    simp only [R.coe_adjoint_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  | add X Y hX hY =>
    simp only [map_add, mul_add, add_mul, hX, hY]

end Complexification

universe u v

/-- Connected real points act on the complexified Lie algebra by inner automorphisms. -/
theorem connectedRealPointsInnerType : ConnectedRealPointsInnerTypeStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R h g
  let u := Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A).toMonoidHom
    (R.toUnits g)
  have hu : u ∈ complexHull R := (complexHull_real R h _).mpr (R.toUnits_mem_hull g)
  obtain ⟨U, hU, hconj⟩ := exists_inner_intertwines R h hu
  have heq : LinearMap.GeneralLinearGroup.ofLinearEquiv
      (R.complexAdjoint g : R.complexLieAlgebra ≃ₗ[ℂ] R.complexLieAlgebra) = U := by
    apply Units.ext
    apply LinearMap.ext
    intro X
    exact complexLieInclusion_injective R
      ((complexAdjoint_intertwines R g X).symm.trans (hconj X))
  exact heq.symm ▸ hU

end Langlands.RealReductive
