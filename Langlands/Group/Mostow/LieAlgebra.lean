import Langlands.Group.Mostow.JordanClosure
import Langlands.Group.ComplexUnitZariskiClosure
import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.Analysis.SpecialFunctions.Exponential
import Langlands.Geometry.Manifold.LinearLieGroup.ExponentialGeneration
import Langlands.Algebra.LinearLieSemisimplicity
import Langlands.Algebra.NilpotentStableFlag
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The complex Lie algebra of a polynomially defined matrix group -/

noncomputable section

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
open Langlands.LinearLieGroup Langlands.Group.AlgebraicMatrixPowers
  Langlands.GroupScheme.GeneralLinear

set_option autoImplicit false

namespace Langlands.Group.Mostow

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## A linear differential equation -/

/-- A solution of `f' = D f` is `t ↦ exp (t D) (f 0)`. -/
theorem eq_exp_smul_apply_of_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (D : V →L[ℂ] V) (f : ℝ → V)
    (hd : ∀ t, HasDerivAt f (D (f t)) t) (t : ℝ) :
    f t = exp (t • D) (f 0) := by
  let : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℂ _
  let R (s : ℝ) : V →L[ℂ] V := exp (s • (-D))
  let g (s : ℝ) : V := R s (f s)
  let r : (V →L[ℂ] V) →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have he : HasDerivAt R (R s * (-D)) s := hasDerivAt_exp_smul_const (-D) s
    have hr := r.hasFDerivAt.comp_hasDerivAt s he
    have h := hr.clm_apply (hd s)
    change HasDerivAt g (R s (-D (f s)) + R s (D (f s))) s at h
    rwa [map_neg, neg_add_cancel] at h
  have h0 := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have hr0 : g 0 = f 0 := by simp [g, R]
  rw [hr0] at h0
  have h := congrArg (fun y => exp (t • D) y) h0
  change (exp (t • D) * R t) (f t) = _ at h
  rw [show R t = exp (-(t • D)) by unfold R; rw [smul_neg],
    ← exp_add_of_commute (Commute.refl (t • D)).neg_right, add_neg_cancel, exp_zero] at h
  exact h

/-- A closed subspace stable under `D` contains the solution of `f' = D f` starting in it. -/
theorem mem_of_hasDerivAt_of_mapsTo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (D : V →L[ℂ] V) (I : Submodule ℂ V) (hI : IsClosed (I : Set V))
    (hD : ∀ z ∈ I, D z ∈ I) (f : ℝ → V) (hd : ∀ t, HasDerivAt f (D (f t)) t) (h0 : f 0 ∈ I)
    (t : ℝ) : f t ∈ I := by
  rw [eq_exp_smul_apply_of_hasDerivAt D f hd t]
  let A : Subalgebra ℂ (V →L[ℂ] V) :=
    { carrier := {Φ | ∀ z ∈ I, Φ z ∈ I}
      mul_mem' := fun {Φ Ψ} hΦ hΨ z hz => hΦ _ (hΨ z hz)
      add_mem' := fun {Φ Ψ} hΦ hΨ z hz => I.add_mem (hΦ z hz) (hΨ z hz)
      algebraMap_mem' := fun c z hz => by
        rw [Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self]
        exact I.smul_mem c hz }
  have hAc : IsClosed (A : Set (V →L[ℂ] V)) := by
    have : (A : Set (V →L[ℂ] V)) = ⋂ z ∈ I, (fun Φ : V →L[ℂ] V => Φ z) ⁻¹' I := by
      ext Φ
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      rfl
    rw [this]
    exact isClosed_biInter fun z _ =>
      hI.preimage ((ContinuousLinearMap.apply ℂ V z).continuous)
  have hDA : t • D ∈ A := fun z hz => Submodule.smul_of_tower_mem I t (hD z hz)
  have hexp : exp (t • D) ∈ A := by
    rw [exp_eq_tsum ℂ]
    exact tsum_mem hAc fun n => A.smul_mem (pow_mem hDA n) _
  exact hexp _ h0

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

/-! ## Conjugation by exponentials preserves ad-stable subspaces -/

/-- If a complex subspace `I` of matrices is stable under `x ↦ Y x - x Y`, then it is stable
under conjugation by `exp Y`. -/
theorem exp_mul_mul_exp_neg_mem (I : Submodule ℂ Mat) (Y : Mat)
    (hY : ∀ x ∈ I, Y * x - x * Y ∈ I) {x : Mat} (hx : x ∈ I) :
    exp Y * x * exp (-Y) ∈ I := by
  let D : Mat →L[ℂ] Mat :=
    LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ Y - LinearMap.mulRight ℂ Y)
  have hD : ∀ z, D z = Y * z - z * Y := fun z => rfl
  let f : ℝ → Mat := fun t => exp (t • Y) * x * exp (t • (-Y))
  have hIc : IsClosed (I : Set Mat) := Submodule.closed_of_finiteDimensional I
  have h := mem_of_hasDerivAt_of_mapsTo D I hIc (fun z hz => by change Y * z - z * Y ∈ I; exact hY z hz) f
    (fun t => by
      have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y t
      have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) t
      have h3 := (h1.mul_const x).mul h2
      refine h3.congr_deriv ?_
      change _ = Y * (exp (t • Y) * x * exp (t • (-Y))) - (exp (t • Y) * x * exp (t • (-Y))) * Y
      noncomm_ring)
    (by simpa [f] using hx) 1
  simpa [f] using h

/-! ## Closedness and complex scalars -/

/-- A subgroup cut out by polynomial equations in the entries and inverse entries is closed. -/
theorem isClosed_of_isPolynomiallyDefined (H : Subgroup (GL ι ℂ))
    (hpoly : IsPolynomiallyDefined H) : IsClosed (H : Set (GL ι ℂ)) := by
  obtain ⟨S, hS⟩ := hpoly
  have hv : Continuous (fun g : GL ι ℂ => values g) := by
    refine continuous_pi fun k => ?_
    cases k with
    | entry i j =>
      exact Units.continuous_val.matrix_elem i j
    | inverseEntry i j =>
      exact Units.continuous_coe_inv.matrix_elem i j
  have : (H : Set (GL ι ℂ)) = ⋂ p ∈ S, {g | MvPolynomial.eval (values g) p = 0} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact hS g
  rw [this]
  exact isClosed_biInter fun p _ =>
    isClosed_eq ((MvPolynomial.continuous_eval p).comp hv) continuous_const

theorem analyticAt_values_expUnit (X : Mat) (k : Coordinate ι) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => values (expUnit Mat (w • X)) k) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => w • X) z := analyticAt_id.smul analyticAt_const
  have hentry {f : ℂ → Mat} (hf : AnalyticAt ℂ f z) (i j : ι) :
      AnalyticAt ℂ (fun w => exp (f w) i j) z := by
    let L : Mat →ₗ[ℂ] ℂ :=
      { toFun := fun A => A i j
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact (L.toContinuousLinearMap.analyticAt _).comp ((exp_analytic (𝕂 := ℂ) (f z)).comp hf)
  cases k with
  | entry i j => exact hentry h i j
  | inverseEntry i j => exact hentry h.neg i j

/-- The one-parameter subgroup of a Lie algebra element of a closed polynomially defined
subgroup extends inside the subgroup to complex parameters. -/
theorem expUnit_complex_smul_mem (H : Subgroup (GL ι ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL ι ℂ))) (X : Mat) (hX : X ∈ lieSubmodule H hH) (z : ℂ) :
    expUnit Mat (z • X) ∈ H := by
  obtain ⟨S, hS⟩ := hpoly
  apply (hS _).mpr
  intro p hp
  let F : ℂ → Coordinate ι → ℂ := fun w => values (expUnit Mat (w • X))
  have ha : AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (F w) p) Set.univ := by
    intro w _
    exact AnalyticAt.aeval_mvPolynomial (f := F) (fun k => analyticAt_values_expUnit X k w) p
  apply Langlands.ComplexUnitZariskiClosure.entire_eq_zero_of_eventually_real ha _ z
  refine Filter.Eventually.of_forall fun t => ?_
  change MvPolynomial.eval (values (expUnit Mat ((t : ℂ) • X))) p = 0
  rw [Complex.coe_smul]
  exact (hS _).mp (show expUnit Mat (t • X) ∈ H from (mem_lieSubmodule hH).mp hX t) p hp

/-- The Lie algebra of a closed polynomially defined subgroup is a complex subspace. -/
theorem complex_smul_mem_lieSubmodule (H : Subgroup (GL ι ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL ι ℂ))) (X : Mat) (hX : X ∈ lieSubmodule H hH) (z : ℂ) :
    z • X ∈ lieSubmodule H hH := by
  change ∀ t : ℝ, expUnit Mat (t • z • X) ∈ H
  intro t
  rw [← Complex.coe_smul, smul_smul]
  exact expUnit_complex_smul_mem H hpoly hH X hX _

/-! ## The complex Lie algebra as endomorphisms -/

/-- The Lie algebra of a closed polynomially defined subgroup `H` of `GL_ι(ℂ)`, as a complex Lie
subalgebra of the endomorphisms of `ι → ℂ`. -/
def lieEnd (H : Subgroup (GL ι ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL ι ℂ))) : LieSubalgebra ℂ (Module.End ℂ (ι → ℂ)) where
  carrier := {f | LinearMap.toMatrix' f ∈ lieSubmodule H hH}
  add_mem' := fun {f g} hf hg => by
    show LinearMap.toMatrix' (f + g) ∈ lieSubmodule H hH
    rw [map_add]
    exact add_mem hf hg
  zero_mem' := by
    show LinearMap.toMatrix' (0 : Module.End ℂ (ι → ℂ)) ∈ lieSubmodule H hH
    rw [map_zero]
    exact zero_mem _
  smul_mem' := fun c f hf => by
    show LinearMap.toMatrix' (c • f) ∈ lieSubmodule H hH
    rw [map_smul]
    exact complex_smul_mem_lieSubmodule H hpoly hH _ hf c
  lie_mem' := fun {f g} hf hg => by
    show LinearMap.toMatrix' (f * g - g * f) ∈ lieSubmodule H hH
    rw [map_sub, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
    exact Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule hH hf hg

theorem mem_lieEnd {H : Subgroup (GL ι ℂ)} {hpoly : IsPolynomiallyDefined H}
    {hH : IsClosed (H : Set (GL ι ℂ))} {f : Module.End ℂ (ι → ℂ)} :
    f ∈ lieEnd H hpoly hH ↔ LinearMap.toMatrix' f ∈ lieSubmodule H hH :=
  Iff.rfl

theorem toLin'_mem_lieEnd {H : Subgroup (GL ι ℂ)} {hpoly : IsPolynomiallyDefined H}
    {hH : IsClosed (H : Set (GL ι ℂ))} {X : Mat} (hX : X ∈ lieSubmodule H hH) :
    Matrix.toLin' X ∈ lieEnd H hpoly hH := by
  rw [mem_lieEnd, LinearMap.toMatrix'_toLin']
  exact hX

/-- The Lie algebra contains the semisimple Jordan part of each of its elements. -/
theorem jordanSemisimplePart_mem_lieEnd (H : Subgroup (GL ι ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL ι ℂ))) (f : Module.End ℂ (ι → ℂ)) (hf : f ∈ lieEnd H hpoly hH) :
    Langlands.LinearAlgebra.jordanSemisimplePart f ∈ lieEnd H hpoly hH := by
  have h := jordanSemisimplePart_mem_lieSubmodule H hpoly hH _ hf
  rwa [Matrix.toLin'_toMatrix'] at h

/-! ## Generation by exponentials -/

/-- An induction principle for a connected closed subgroup: a property of its elements that holds
for `1`, is closed under products and holds for the exponentials of the Lie algebra holds
everywhere. -/
theorem induction_exp (H : Subgroup (GL ι ℂ)) (hH : IsClosed (H : Set (GL ι ℂ)))
    (hconn : IsConnected (H : Set (GL ι ℂ))) {P : H → Prop} (h1 : P 1)
    (hmul : ∀ a b, P a → P b → P (a * b))
    (hexp : ∀ Y ∈ lieSubmodule H hH, ∀ g : H, ((g : GL ι ℂ) : Mat) = exp Y → P g) (g : H) :
    P g := by
  have E := isExpLieAlgebra_of_isClosed H hH
  have hconn' : ConnectedSpace H := Subtype.connectedSpace hconn
  have hg : g ∈ Subgroup.closure (Set.range E.expG) := by
    rw [E.closure_range_expG]
    change g ∈ connectedComponent (1 : H)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ g
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨Y, rfl⟩ := hx
    exact hexp Y Y.2 _ rfl
  | inv_mem x hx =>
    obtain ⟨Y, rfl⟩ := hx
    exact hexp (-(Y : Mat)) (neg_mem Y.2) _ rfl
  | one => exact h1
  | mul x y _ _ hx hy => exact hmul x y hx hy

/-- A subgroup of a connected closed subgroup that is stable under conjugation by the
exponentials of the Lie algebra is normal. -/
theorem normal_of_conj_exp_mem (H : Subgroup (GL ι ℂ)) (hH : IsClosed (H : Set (GL ι ℂ)))
    (hconn : IsConnected (H : Set (GL ι ℂ))) (N : Subgroup H)
    (hN : ∀ Y ∈ lieSubmodule H hH, ∀ g : H, ((g : GL ι ℂ) : Mat) = exp Y →
      ∀ n ∈ N, g * n * g⁻¹ ∈ N) : N.Normal := by
  refine ⟨fun n hn g => ?_⟩
  revert n
  refine induction_exp H hH hconn (P := fun g => ∀ n ∈ N, g * n * g⁻¹ ∈ N) ?_ ?_ hN g
  · intro n hn
    simpa using hn
  · intro a b ha hb n hn
    have h := ha _ (hb n hn)
    rwa [show a * (b * n * b⁻¹) * a⁻¹ = a * b * n * (a * b)⁻¹ by group] at h

/-! ## Invariant subspaces -/

/-- A subspace stable under every `exp (t X)`, `t` real, is stable under `X`. -/
theorem mulVec_mem_of_forall_exp (W : Submodule ℂ (ι → ℂ)) (X : Mat)
    (h : ∀ t : ℝ, ∀ v ∈ W, exp (t • X) *ᵥ v ∈ W) (v : ι → ℂ) (hv : v ∈ W) : X *ᵥ v ∈ W := by
  let L : Mat →L[ℝ] (ι → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => M *ᵥ v
      map_add' := fun M M' => Matrix.add_mulVec M M' v
      map_smul' := fun c M => Matrix.smul_mulVec c M v }
  have hd : HasDerivAt (fun t : ℝ => exp (t • X) *ᵥ v) (X *ᵥ v) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    rw [zero_smul, exp_zero, one_mul] at h2
    exact h2
  have hWc : IsClosed (W : Set (ι → ℂ)) := Submodule.closed_of_finiteDimensional W
  apply hWc.mem_of_tendsto hd.tendsto_slope_zero
  refine Filter.Eventually.of_forall fun t => ?_
  refine Submodule.smul_of_tower_mem W _ (W.sub_mem (h _ v hv) ?_)
  simpa using hv

/-- A subspace stable under `X` is stable under `exp X`. -/
theorem exp_mulVec_mem (W : Submodule ℂ (ι → ℂ)) (X : Mat) (h : ∀ v ∈ W, X *ᵥ v ∈ W)
    (v : ι → ℂ) (hv : v ∈ W) : exp X *ᵥ v ∈ W := by
  let A : Subalgebra ℂ Mat :=
    { carrier := {M | ∀ w ∈ W, M *ᵥ w ∈ W}
      mul_mem' := fun {M M'} hM hM' w hw => by
        rw [← Matrix.mulVec_mulVec]
        exact hM _ (hM' w hw)
      add_mem' := fun {M M'} hM hM' w hw => by
        rw [Matrix.add_mulVec]
        exact W.add_mem (hM w hw) (hM' w hw)
      algebraMap_mem' := fun c w hw => by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact W.smul_mem c hw }
  have hAc : IsClosed (A : Set Mat) := by
    have : (A : Set Mat) = ⋂ w ∈ W, (fun M : Mat => M *ᵥ w) ⁻¹' W := by
      ext M
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
      rfl
    rw [this]
    refine isClosed_biInter fun w _ => (Submodule.closed_of_finiteDimensional W).preimage ?_
    exact (LinearMap.toContinuousLinearMap
      ({ toFun := fun M : Mat => M *ᵥ w
         map_add' := fun M M' => Matrix.add_mulVec M M' w
         map_smul' := fun c M => Matrix.smul_mulVec c M w } : Mat →ₗ[ℂ] _)).continuous
  have hX : X ∈ A := h
  have hexp : exp X ∈ A := by
    rw [exp_eq_tsum ℂ]
    exact tsum_mem hAc fun n => A.smul_mem (pow_mem hX n) _
  exact hexp v hv

end Langlands.Group.Mostow
