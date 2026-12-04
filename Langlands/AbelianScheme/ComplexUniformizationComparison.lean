import Langlands.AbelianScheme.ComplexPeriodTorsion
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-! # Comparison of holomorphic uniformizations with a complex exponential -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.Picard

/-- A discrete additive subgroup of a real topological vector space contains no
nonzero vector together with all of its real multiples. -/
theorem eq_zero_of_forall_real_smul_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousSMul ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    {v : V} (h : ∀ t : ℝ, t • v ∈ Λ) : v = 0 := by
  let s : ℕ → Λ := fun n => ⟨(1 / ((n : ℝ) + 1)) • v, h _⟩
  have hs : Tendsto s atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    show Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • v) atTop (𝓝 ((0 : Λ) : V))
    rw [Submodule.coe_zero, ← zero_smul ℝ v]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v
  rw [nhds_discrete, tendsto_pure] at hs
  obtain ⟨n, hn⟩ := hs.exists
  have hn' : (1 / ((n : ℝ) + 1)) • v = 0 := congrArg Subtype.val hn
  rcases smul_eq_zero.mp hn' with h0 | h0
  · exact absurd h0 (by positivity)
  · exact h0

variable {A : AbelianScheme ComplexBase}

/-- A tangent vector at the identity is determined by its values on the germs of
local regular functions. -/
theorem complexTangentValue_injective {t t' : ComplexLie A}
    (h : ∀ (U : A.X.left.Opens)
      (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U)
      (a : Γ(A.X.left, U)), complexTangentValue A t U hu a = complexTangentValue A t' U hu a) :
    t = t' := by
  let e : GroupScheme.rationalPoints A.toGrp := 1
  let := stalkAlgebraOver A.X.hom (e.left (IsLocalRing.closedPoint ℂ))
  let := (rationalStalkAugmentation A.X.hom e.left (Over.w e)).toRingHom.toAlgebra
  apply (tangentSpaceAtPointDerivationEquiv A.X e).injective
  ext s
  obtain ⟨U, hu, a, rfl⟩ := A.X.left.presheaf.exists_germ_eq s
  exact h U hu a

namespace ComplexExponential

variable (E : ComplexExponential A)

theorem exp_zero_mem (U : A.X.left.Opens)
    (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    (E.exp 0).toMul.left (IsLocalRing.closedPoint ℂ) ∈ U := by
  rw [map_zero]
  exact hu

/-- The complex derivative at the origin of a local function along the exponential is
its algebraic tangent value, by the derivative normalization. -/
theorem fderiv_localValue_apply (U : A.X.left.Opens)
    (hu : (1 : GroupScheme.rationalPoints A.toGrp).left (IsLocalRing.closedPoint ℂ) ∈ U)
    (a : Γ(A.X.left, U)) (w : Fin E.dimension → ℂ) :
    fderiv ℂ (fun y => complexLocalValue A (E.exp y) U a) 0 w =
      complexTangentValue A (E.coordinates w) U hu a := by
  have hd := (E.analyticAt 0 U a (E.exp_zero_mem U hu)).differentiableAt.hasFDerivAt
  have hd' : HasFDerivAt (fun y => complexLocalValue A (E.exp y) U a)
      (fderiv ℂ (fun y => complexLocalValue A (E.exp y) U a) 0) ((0 : ℂ) • w) := by
    rw [zero_smul]
    exact hd
  have hl : HasDerivAt (fun z : ℂ => z • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  have h1 := hd'.comp_hasDerivAt (0 : ℂ) hl
  have h2 : HasDerivAt ((fun y => complexLocalValue A (E.exp y) U a) ∘ fun z : ℂ => z • w)
      (complexTangentValue A (E.coordinates w) U hu a) 0 := E.derivative w U a hu
  exact h1.unique h2

/-- The kernel of the exponential is a discrete subset. -/
theorem isDiscrete_ker : IsDiscrete (E.exp.ker : Set (Fin E.dimension → ℂ)) :=
  isDiscrete_iff_discreteTopology.mpr E.discrete

/-- The exponential is a covering map for the complex point topology. -/
theorem isCoveringMap : @IsCoveringMap _ _ _ (complexPointTopology A) E.exp := by
  let := complexPointTopology A
  exact (E.quotient.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    E.isDiscrete_ker).isCoveringMap

/-- The period lattice is countable. -/
instance countable_periodLattice : Countable E.periodLattice :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

variable {d : ℕ} (ψ : (Fin d → ℂ) →+ ComplexPoints A)
  (hψ : Continuous[_, complexPointTopology A] ψ)

include hψ in
theorem existsUnique_lift :
    ∃! F : C(Fin d → ℂ, Fin E.dimension → ℂ), F 0 = 0 ∧ E.exp ∘ F = ψ := by
  let := complexPointTopology A
  exact E.isCoveringMap.existsUnique_continuousMap_lifts ⟨ψ, hψ⟩ 0 0 (by simp)

/-- The continuous lift of a continuous additive map through the exponential,
normalized at the origin. -/
def lift : C(Fin d → ℂ, Fin E.dimension → ℂ) :=
  Classical.choose (E.existsUnique_lift ψ hψ).exists

theorem lift_zero : E.lift ψ hψ 0 = 0 :=
  (Classical.choose_spec (E.existsUnique_lift ψ hψ).exists).1

@[simp]
theorem exp_lift (x : Fin d → ℂ) : E.exp (E.lift ψ hψ x) = ψ x :=
  congrFun (Classical.choose_spec (E.existsUnique_lift ψ hψ).exists).2 x

theorem lift_add (x y : Fin d → ℂ) :
    E.lift ψ hψ (x + y) = E.lift ψ hψ x + E.lift ψ hψ y := by
  have hmem : ∀ x, E.lift ψ hψ (x + y) - E.lift ψ hψ x - E.lift ψ hψ y ∈ E.periodLattice :=
    fun x => by
      change E.exp _ = 0
      simp only [map_sub, exp_lift, map_add, sub_sub, sub_self]
  let g : (Fin d → ℂ) → E.periodLattice := fun x => ⟨_, hmem x⟩
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    fun_prop
  have hconst : g x = g 0 := PreconnectedSpace.constant inferInstance hg
  have h0 := congrArg Subtype.val hconst
  simp only [g, zero_add, lift_zero, sub_zero, sub_self] at h0
  rw [sub_sub, sub_eq_zero] at h0
  exact h0

/-- The lift as an additive map. -/
def liftAddHom : (Fin d → ℂ) →+ (Fin E.dimension → ℂ) where
  toFun := E.lift ψ hψ
  map_zero' := E.lift_zero ψ hψ
  map_add' := E.lift_add ψ hψ

/-- The lift as a continuous real linear map. -/
def liftRealLinear : (Fin d → ℂ) →L[ℝ] (Fin E.dimension → ℂ) :=
  (E.liftAddHom ψ hψ).toRealLinearMap (E.lift ψ hψ).continuous

@[simp]
theorem liftRealLinear_apply (x : Fin d → ℂ) : E.liftRealLinear ψ hψ x = E.lift ψ hψ x := rfl

variable (hψa : ∀ (U : A.X.left.Opens) (a : Γ(A.X.left, U)),
  (ψ 0).toMul.left (IsLocalRing.closedPoint ℂ) ∈ U →
    AnalyticAt ℂ (fun y => complexLocalValue A (ψ y) U a) 0)

include hψa in
/-- Holomorphy of the uniformization makes the real linear lift commute with
multiplication by `i`. -/
theorem lift_I_smul (v : Fin d → ℂ) :
    E.lift ψ hψ (Complex.I • v) = Complex.I • E.lift ψ hψ v := by
  apply E.coordinates.injective
  apply complexTangentValue_injective
  intro U hu a
  rw [← E.fderiv_localValue_apply U hu a, ← E.fderiv_localValue_apply U hu a]
  have hψ0 : (ψ 0).toMul.left (IsLocalRing.closedPoint ℂ) ∈ U := by
    rw [map_zero]
    exact hu
  have hG := (hψa U a hψ0).differentiableAt.hasFDerivAt
  have hD := (E.analyticAt 0 U a (E.exp_zero_mem U hu)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (𝕜 := ℝ) (fun y => complexLocalValue A (ψ y) U a)
      ((fderiv ℂ (fun y => complexLocalValue A (E.exp y) U a) 0).restrictScalars ℝ |>.comp
        (E.liftRealLinear ψ hψ)) 0 := by
    have h1 : HasFDerivAt (𝕜 := ℝ) (fun y => complexLocalValue A (E.exp y) U a)
        ((fderiv ℂ (fun y => complexLocalValue A (E.exp y) U a) 0).restrictScalars ℝ)
        (E.liftRealLinear ψ hψ 0) := by
      rw [map_zero]
      exact hD.restrictScalars ℝ
    have h2 := h1.comp (0 : Fin d → ℂ) (E.liftRealLinear ψ hψ).hasFDerivAt
    convert h2 using 1
    funext y
    simp
  have huniq := (hG.restrictScalars ℝ).unique hcomp
  have e1 := congrArg (fun T : (Fin d → ℂ) →L[ℝ] ℂ => T (Complex.I • v)) huniq
  have e2 := congrArg (fun T : (Fin d → ℂ) →L[ℝ] ℂ => T v) huniq
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
    Function.comp_apply, liftRealLinear_apply] at e1 e2
  rw [← e1, map_smul, e2, ← map_smul]

/-- The complex linear lift of a holomorphic uniformization through the exponential. -/
def liftLinear : (Fin d → ℂ) →ₗ[ℂ] (Fin E.dimension → ℂ) where
  toFun := E.lift ψ hψ
  map_add' := E.lift_add ψ hψ
  map_smul' z v := by
    have key : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (w : W),
        z • w = z.re • w + z.im • (Complex.I • w) := fun w => by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rw [RingHom.id_apply, key v, key (E.lift ψ hψ v)]
    change E.liftRealLinear ψ hψ _ = _
    rw [map_add, map_smul, map_smul, liftRealLinear_apply, liftRealLinear_apply,
      E.lift_I_smul ψ hψ hψa]

@[simp]
theorem liftLinear_apply (x : Fin d → ℂ) : E.liftLinear ψ hψ hψa x = E.lift ψ hψ x := rfl

theorem exp_liftLinear (x : Fin d → ℂ) : E.exp (E.liftLinear ψ hψ hψa x) = ψ x :=
  E.exp_lift ψ hψ x

variable {Λ : Submodule ℤ (Fin d → ℂ)} (hker : ∀ x, ψ x = 0 ↔ x ∈ Λ)

include hker in
theorem liftLinear_injective [DiscreteTopology Λ] :
    Function.Injective (E.liftLinear ψ hψ hψa) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply eq_zero_of_forall_real_smul_mem Λ
  intro t
  rw [← hker, ← E.exp_lift ψ hψ, ← liftRealLinear_apply, map_smul, liftRealLinear_apply]
  rw [liftLinear_apply] at hv
  rw [hv, smul_zero, map_zero]

theorem liftLinear_surjective (hsurj : Function.Surjective ψ) :
    Function.Surjective (E.liftLinear ψ hψ hψa) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  set R := LinearMap.range (E.liftLinear ψ hψ hψa)
  have hs : Function.Surjective (fun l : E.periodLattice => R.mkQ (l : Fin E.dimension → ℂ)) := by
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective R q
    obtain ⟨x, hx⟩ := hsurj (E.exp w)
    refine ⟨⟨w - E.liftLinear ψ hψ hψa x, ?_⟩, ?_⟩
    · change E.exp _ = 0
      rw [map_sub, exp_liftLinear, hx, sub_self]
    · simp only [Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      simp [R]
  have hcount : Countable ((Fin E.dimension → ℂ) ⧸ R) := hs.countable
  obtain ⟨w, hw⟩ : ∃ w, w ∉ R := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun w _ => hall w)
  let q := R.mkQ w
  have hq : q ≠ 0 := by
    simp only [q, Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hw
  have hinj : Function.Injective (fun z : ℂ => z • q) := smul_left_injective ℂ hq
  exact not_countable_complex (Set.countable_univ_iff.mpr hinj.countable)

include hker in
theorem liftLinear_map_eq [DiscreteTopology Λ] (hsurj : Function.Surjective ψ) :
    Λ.map ((E.liftLinear ψ hψ hψa).restrictScalars ℤ) = E.periodLattice := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    change E.exp (E.liftLinear ψ hψ hψa x) = 0
    rw [exp_liftLinear]
    exact (hker x).mpr hx
  · intro hw
    obtain ⟨x, rfl⟩ := E.liftLinear_surjective ψ hψ hψa hsurj w
    refine ⟨x, (hker x).mp ?_, rfl⟩
    rw [← exp_liftLinear E ψ hψ hψa]
    exact hw

/-- A holomorphic uniformization of the complex points with kernel `Λ` is identified with
the exponential by a complex linear isomorphism of the covering spaces. -/
def uniformizationEquiv [DiscreteTopology Λ] (hsurj : Function.Surjective ψ) :
    (Fin d → ℂ) ≃ₗ[ℂ] (Fin E.dimension → ℂ) :=
  LinearEquiv.ofBijective (E.liftLinear ψ hψ hψa)
    ⟨E.liftLinear_injective ψ hψ hψa hker, E.liftLinear_surjective ψ hψ hψa hsurj⟩

theorem exp_uniformizationEquiv [DiscreteTopology Λ] (hsurj : Function.Surjective ψ)
    (x : Fin d → ℂ) : E.exp (E.uniformizationEquiv ψ hψ hψa hker hsurj x) = ψ x :=
  E.exp_lift ψ hψ x

theorem map_uniformizationEquiv [DiscreteTopology Λ] (hsurj : Function.Surjective ψ) :
    Λ.map ((E.uniformizationEquiv ψ hψ hψa hker hsurj).toLinearMap.restrictScalars ℤ) =
      E.periodLattice :=
  E.liftLinear_map_eq ψ hψ hψa hker hsurj

end ComplexExponential

/-- Homomorphisms of complex abelian schemes are determined by their maps on complex
points, since the source is reduced and of finite type and the target is separated. -/
theorem complexPointMap_injective {A B : AbelianScheme ComplexBase} {g g' : A ⟶ B}
    (h : complexPointMap g = complexPointMap g') : g = g' := by
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ
      A.X.left A.X.hom
  have hh : (groupHom g).hom.hom = (groupHom g').hom.hom :=
    GroupScheme.hom_ext_rationalPoints fun z =>
      congrArg Additive.toMul (DFunLike.congr_fun h (Additive.ofMul z))
  exact Additive.toMul.injective (Grp.hom_ext _ _ hh)

namespace ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {A B : AbelianScheme ComplexBase}

/-- If an algebraic homomorphism carries `exp_A x` to `exp_B (f x)` for a complex linear
`f`, then `f` is its Lie differential in the chosen coordinates. -/
theorem coordinateDifferential_eq_of_exp (g : A ⟶ B)
    (f : (Fin (u.obj A).dimension → ℂ) →ₗ[ℂ] (Fin (u.obj B).dimension → ℂ))
    (h : ∀ x, complexPointMap g ((u.obj A).exp x) = (u.obj B).exp (f x)) :
    u.coordinateDifferential g = f := by
  have hmem : ∀ y, f y - u.coordinateDifferential g y ∈ (u.obj B).periodLattice := fun y => by
    change (u.obj B).exp _ = 0
    rw [map_sub, ← h, ← u.naturality g y]
    exact sub_self _
  refine LinearMap.ext fun x => ?_
  have h0 := eq_zero_of_forall_real_smul_mem (u.obj B).periodLattice
    (v := f x - u.coordinateDifferential g x) fun t => by
      have ht := hmem ((t : ℂ) • x)
      rwa [map_smul, map_smul, ← smul_sub, Complex.coe_smul] at ht
  exact (sub_eq_zero.mp h0).symm

/-- Two algebraic homomorphisms with the same Lie differential are equal. -/
theorem eq_of_coordinateDifferential_eq {g g' : A ⟶ B}
    (h : u.coordinateDifferential g = u.coordinateDifferential g') : g = g' := by
  apply complexPointMap_injective
  refine AddMonoidHom.ext fun p => ?_
  let := complexPointTopology A
  obtain ⟨x, rfl⟩ := (u.obj A).quotient.surjective p
  rw [← u.naturality g x, ← u.naturality g' x]
  exact congrArg (u.obj B).exp (LinearMap.congr_fun h x)

end ComplexExponentialSystem

end Langlands.AbelianScheme
