import Langlands.Representation.Archimedean.RelativeCohomologyMaps
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Langlands.Automorphic.CuspidalAdmissible.PolynomialRayleigh

/-! # Finite products of `(𝔤, K)`-modules and the action of `𝔨` on orbit spans

For a finite family of `(𝔤, K)`-modules the componentwise actions make the product a
`(𝔤, K)`-module. In a `(𝔤, K)`-module of a compatible pair, every element of `𝔨` maps a vector
into the span of its `K`-orbit, so a polynomial in elements of `𝔨` acts locally finitely.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Pi

variable {K L ι : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- The componentwise action of `K` on a product of representations. -/
def piRepresentation (ρ : ∀ i, Representation ℂ K (V i)) : Representation ℂ K (∀ i, V i) where
  toFun k := LinearMap.pi fun i => ρ i k ∘ₗ LinearMap.proj i
  map_one' := by
    apply LinearMap.ext
    intro v
    funext i
    simp
  map_mul' k k' := by
    apply LinearMap.ext
    intro v
    funext i
    simp

@[simp]
theorem piRepresentation_apply (ρ : ∀ i, Representation ℂ K (V i)) (k : K) (v : ∀ i, V i)
    (i : ι) : piRepresentation ρ k v i = ρ i k (v i) :=
  rfl

/-- The componentwise Lie action on a product of modules. -/
def piLieAction (π : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (V i)) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (∀ i, V i) where
  toFun X := LinearMap.pi fun i => π i X ∘ₗ LinearMap.proj i
  map_add' X Y := by
    apply LinearMap.ext
    intro v
    funext i
    simp
  map_smul' c X := by
    apply LinearMap.ext
    intro v
    funext i
    simp
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro v
    funext i
    simp only [LieHom.map_lie, Ring.lie_def, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply]

@[simp]
theorem piLieAction_apply (π : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (V i)) (X : L) (v : ∀ i, V i)
    (i : ι) : piLieAction π X v i = π i X (v i) :=
  rfl

/-- Componentwise coefficient intertwiners give an intertwiner of the products. -/
def piMapCoefficientIntertwiners {ρ : ∀ i, Representation ℂ K (V i)}
    {π : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (V i)} {σ : ∀ i, Representation ℂ K (W i)}
    {τ : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (W i)}
    (f : ∀ i, coefficientIntertwiners (ρ i) (π i) (σ i) (τ i)) :
    coefficientIntertwiners (piRepresentation ρ) (piLieAction π) (piRepresentation σ)
      (piLieAction τ) :=
  ⟨LinearMap.pi fun i => (f i).1 ∘ₗ LinearMap.proj i, mem_coefficientIntertwiners.mpr
    ⟨fun k v => funext fun i => (mem_coefficientIntertwiners.mp (f i).2).1 k (v i),
      fun X v => funext fun i => (mem_coefficientIntertwiners.mp (f i).2).2 X (v i)⟩⟩

@[simp]
theorem piMapCoefficientIntertwiners_apply {ρ : ∀ i, Representation ℂ K (V i)}
    {π : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (V i)} {σ : ∀ i, Representation ℂ K (W i)}
    {τ : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (W i)}
    (f : ∀ i, coefficientIntertwiners (ρ i) (π i) (σ i) (τ i)) (v : ∀ i, V i) (i : ι) :
    (piMapCoefficientIntertwiners f).1 v i = (f i).1 (v i) :=
  rfl

/-- A vector of a finite product is `K`-finite if all its components are. -/
theorem isFiniteVector_pi [Finite ι] (ρ : ∀ i, Representation ℂ K (V i)) {v : ∀ i, V i}
    (hv : ∀ i, FiniteVectors.IsFiniteVector (ρ i) (v i)) :
    FiniteVectors.IsFiniteVector (piRepresentation ρ) v := by
  classical
  have := Fintype.ofFinite ι
  let S : Submodule ℂ (∀ i, V i) :=
    ⨆ i, (FiniteVectors.orbitSpan (ρ i) (v i)).map (LinearMap.single ℂ V i)
  have hS : ∀ i, FiniteDimensional ℂ ((FiniteVectors.orbitSpan (ρ i) (v i)).map
      (LinearMap.single ℂ V i)) := fun i => by
    have : Module.Finite ℂ (FiniteVectors.orbitSpan (ρ i) (v i)) := hv i
    infer_instance
  have hle : FiniteVectors.orbitSpan (piRepresentation ρ) v ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change piRepresentation ρ k v ∈ S
    rw [← Finset.univ_sum_single (piRepresentation ρ k v)]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem i
      ⟨ρ i k (v i), FiniteVectors.action_mem_orbitSpan (ρ i) k (v i), rfl⟩
  exact Submodule.finiteDimensional_of_le hle

/-- Each component of a `K`-finite vector of a product is `K`-finite. -/
theorem IsFiniteVector.pi_apply (ρ : ∀ i, Representation ℂ K (V i)) {v : ∀ i, V i}
    (hv : FiniteVectors.IsFiniteVector (piRepresentation ρ) v) (i : ι) :
    FiniteVectors.IsFiniteVector (ρ i) (v i) := by
  let T : (piRepresentation ρ).IntertwiningMap (ρ i) :=
    { toLinearMap := LinearMap.proj i
      isIntertwining' := fun _ => by ext; rfl }
  exact FiniteVectors.IsFiniteVector.map T hv

variable [TopologicalSpace K] (P : HarishChandraPair K L)

/-- A finite product of `(𝔤, K)`-modules, with the componentwise actions, is a
`(𝔤, K)`-module. -/
theorem IsGKModule.pi [Finite ι] {ρ : ∀ i, Representation ℂ K (V i)}
    {π : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (V i)} (h : ∀ i, P.IsGKModule (ρ i) (π i)) :
    P.IsGKModule (piRepresentation ρ) (piLieAction π) := by
  classical
  have := Fintype.ofFinite ι
  have hsum (ℓ : (∀ i, V i) →ₗ[ℂ] ℂ) (w : ∀ i, V i) :
      ℓ w = ∑ i, (ℓ ∘ₗ LinearMap.single ℂ V i) (w i) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    rfl
  refine ⟨fun v => isFiniteVector_pi ρ fun i => (h i).1 (v i), fun v ℓ => ?_,
    fun γ X hγ v ℓ => ?_, fun k X v => funext fun i => (h i).2.2.2 k X (v i)⟩
  · have he : (fun k : K => ℓ (piRepresentation ρ k v)) =
        fun k => ∑ i, (ℓ ∘ₗ LinearMap.single ℂ V i) (ρ i k (v i)) := by
      funext k
      rw [hsum]
      rfl
    rw [he]
    exact continuous_finsetSum _ fun i _ => (h i).2.1 (v i) _
  · have he : (fun t : ℝ => ℓ (piRepresentation ρ (γ t) v)) =
        fun t => ∑ i, (ℓ ∘ₗ LinearMap.single ℂ V i) (ρ i (γ t) (v i)) := by
      funext t
      rw [hsum]
      rfl
    rw [he, hsum]
    exact HasDerivAt.fun_sum fun i _ => (h i).2.2.1 γ X hγ (v i) _

end Pi

section OrbitSpan

variable {K L V : Type*} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] {P : HarishChandraPair K L}
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- In a `(𝔤, K)`-module of a compatible pair, every element of `𝔨` maps a vector into the
span of its `K`-orbit: along a tangent curve the orbit stays in that span, and the
elements of `𝔨` are complex combinations of tangent vectors. -/
theorem IsGKModule.lie_mem_orbitSpan (hP : P.IsCompatible) (h : P.IsGKModule ρ π) {X : L}
    (hX : X ∈ P.kAlgebra) (v : V) : π X v ∈ FiniteVectors.orbitSpan ρ v := by
  have htan : ∀ Y ∈ {Y : L | ∃ γ : ℝ → K, P.IsTangent γ Y},
      π Y v ∈ FiniteVectors.orbitSpan ρ v := by
    rintro Y ⟨γ, hγ⟩
    by_contra hY
    obtain ⟨ℓ, hℓ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hY inferInstance
    have hzero : (fun t : ℝ => ℓ (ρ (γ t) v)) = fun _ => 0 := by
      funext t
      have hmem : ℓ (ρ (γ t) v) ∈ (FiniteVectors.orbitSpan ρ v).map ℓ :=
        Submodule.mem_map_of_mem (FiniteVectors.action_mem_orbitSpan ρ (γ t) v)
      rw [hmap] at hmem
      exact (Submodule.mem_bot ℂ).mp hmem
    have hd := h.2.2.1 γ Y hγ v ℓ
    rw [hzero] at hd
    exact hℓ (hd.unique (hasDerivAt_const 0 0))
  have hspan := hP.kAlgebra_le_span_tangent X hX
  clear hX
  induction hspan using Submodule.span_induction with
  | mem Y hY => exact htan Y hY
  | zero => simp
  | add Y Y' _ _ hY hY' =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hY hY'
  | smul c Y _ hY =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ c hY

/-- In a `(𝔤, K)`-module of a compatible pair, a sum of squares of elements of `𝔨` acts
locally finitely: every vector is killed by a monic polynomial in it. -/
theorem IsGKModule.exists_monic_aeval_sum_sq_eq_zero (hP : P.IsCompatible)
    (h : P.IsGKModule ρ π) {J : Type*} [Fintype J] (Y : J → L) (hY : ∀ j, Y j ∈ P.kAlgebra)
    (v : V) : ∃ p : Polynomial ℂ, p.Monic ∧
      Polynomial.aeval (∑ j, π (Y j) ^ 2) p v = 0 := by
  let W := FiniteVectors.orbitSpan ρ v
  have hW : FiniteDimensional ℂ W := h.1 v
  have hWY (j : J) : ∀ u ∈ W, π (Y j) u ∈ W := fun u hu =>
    FiniteVectors.orbitSpan_le ρ u (FiniteVectors.orbitSubrepresentation ρ v) hu
      (h.lie_mem_orbitSpan hP (hY j) u)
  have hWH : ∀ u ∈ W, (∑ j, π (Y j) ^ 2) u ∈ W := by
    intro u hu
    rw [LinearMap.sum_apply]
    exact W.sum_mem fun j _ => by
      rw [pow_two, Module.End.mul_apply]
      exact hWY j _ (hWY j u hu)
  let S : Module.End ℂ W := (∑ j, π (Y j) ^ 2).restrict hWH
  refine ⟨minpoly ℂ S, minpoly.monic (Algebra.IsIntegral.isIntegral S), ?_⟩
  have h0 := Langlands.Automorphic.CuspidalAdmissible.aeval_restrict_apply _ hWH (minpoly ℂ S) ⟨v, FiniteVectors.self_mem_orbitSpan ρ v⟩
  rw [minpoly.aeval, LinearMap.zero_apply, Submodule.coe_zero] at h0
  exact h0.symm

end OrbitSpan

end Langlands.Archimedean.HarishChandraPair
