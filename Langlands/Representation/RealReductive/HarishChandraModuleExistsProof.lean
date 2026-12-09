import Langlands.Representation.RealReductive.HarishChandraModuleExists
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-!
# Proof that every Fréchet representation has a Harish-Chandra module

For `R : RealReductiveGroup 𝔸 G` with `K = R.maximalCompact` and a Fréchet representation `π`,
this module constructs the action `harishChandraKAction R π` of `K` and the action
`harishChandraLieAction R π` of `𝔤_ℂ = R.complexLieAlgebra` on the smooth `K`-finite vectors
`harishChandraSpace R π = V_K ∩ V^∞`, proves `IsHarishChandraModuleOf R π` for them
(`isHarishChandraModuleOf_harishChandra`), and so proves
`HarishChandraModuleExistsStatement` (`harishChandraModuleExists`).

The analytic input is `Langlands.Representation.RealReductive.SmoothVectorsLie`. The
`K`-stability of `V_K ∩ V^∞` follows from the `G`-stability of `V^∞`; the stability under
`dπ(X)` from equivariance and linearity in `X`, by a finite-dimensional span argument that does
not use connectedness of `K`; the complex-linear extension of `X ↦ dπ(X)` is a Lie algebra
homomorphism because `X ↦ dπ(X)` is one of real Lie algebras; and the `(𝔤_ℂ, K)`-module
conditions are checked on finite-dimensional subspaces, where every linear form extends to a
continuous linear form on the carrier (Borel–Wallach 2000, 0.2.4–0.2.6; Knapp 1986,
Propositions 3.9, 3.11 and 8.5).
-/

noncomputable section

open Filter Topology Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.FiniteVectors

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{v, w} G)

namespace HarishChandraSpace

variable {R π}

/-- Elements of `V_K ∩ V^∞` are smooth. -/
theorem smooth {x : π.Space} (hx : x ∈ harishChandraSpace R π) :
    x ∈ smoothVectorsFrechet R π :=
  ((mem_harishChandraSpace_iff R π x).mp hx).2

/-- Elements of `V_K ∩ V^∞` are `K`-finite. -/
theorem kFinite {x : π.Space} (hx : x ∈ harishChandraSpace R π) :
    IsFiniteVector (π.linearRepresentation.comp R.maximalCompact.subtype) x :=
  ((mem_harishChandraSpace_iff R π x).mp hx).1

/-- **`V_K ∩ V^∞` is `K`-stable.** -/
theorem action_mem (k : R.maximalCompact) {x : π.Space} (hx : x ∈ harishChandraSpace R π) :
    π.action (k : G) x ∈ harishChandraSpace R π :=
  (mem_harishChandraSpace_iff R π _).mpr ⟨(kFinite hx).action k,
    action_mem_smoothVectorsFrechet (k : G) (smooth hx)⟩

/-- **`V_K ∩ V^∞` is stable under the derivatives.** For `v ∈ V_K ∩ V^∞`, the span `S` of the
`K`-orbit of `v` is finite-dimensional and consists of smooth vectors; the sum `T` of the images
of `S` under `dπ(bⱼ)`, for a basis `(bⱼ)` of the Lie algebra, is finite-dimensional; and
`π(k) dπ(X) v = dπ(Ad(k) X) π(k) v ∈ T` by equivariance and linearity in `X`. -/
theorem lieDerivative_mem (X : R.lieAlgebra) {v : π.Space}
    (hv : v ∈ harishChandraSpace R π) :
    lieDerivativeFrechet R π X v ∈ harishChandraSpace R π := by
  refine (mem_harishChandraSpace_iff R π _).mpr ⟨?_, lieDerivativeFrechet_mem (smooth hv) X⟩
  set ρK := π.linearRepresentation.comp R.maximalCompact.subtype
  set S := orbitSpan ρK v
  have hS : FiniteDimensional ℂ S := kFinite hv
  have hSsmooth : S ≤ smoothVectorsFrechet R π := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact action_mem_smoothVectorsFrechet (k : G) (smooth hv)
  let b := Module.finBasis ℝ R.lieAlgebra
  let D : Fin (Module.finrank ℝ R.lieAlgebra) → S →ₗ[ℂ] π.Space := fun j =>
    { toFun := fun w => lieDerivativeFrechet R π (b j) w
      map_add' := fun w w' => lieDerivativeFrechet_add (hSsmooth w.2) (hSsmooth w'.2) (b j)
      map_smul' := fun c w => lieDerivativeFrechet_smul (hSsmooth w.2) c (b j) }
  set T : Submodule ℂ π.Space := ⨆ j, LinearMap.range (D j)
  have hT : FiniteDimensional ℂ T := inferInstance
  have hmemT : ∀ w ∈ S, ∀ Y : R.lieAlgebra, lieDerivativeFrechet R π Y w ∈ T := by
    intro w hw Y
    have hY : lieDerivativeFrechet R π Y w =
        ∑ j, (b.repr Y j) • lieDerivativeFrechet R π (b j) w := by
      have h := congrArg (lieDerivativeLinear (hSsmooth hw)) (b.sum_repr Y)
      rw [map_sum] at h
      simp only [map_smul, lieDerivativeLinear_apply] at h
      exact h.symm
    rw [hY]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hj : lieDerivativeFrechet R π (b j) w ∈ T :=
      (le_iSup (fun j => LinearMap.range (D j)) j) ⟨⟨w, hw⟩, rfl⟩
    exact T.smul_of_tower_mem _ hj
  have hle : orbitSpan ρK (lieDerivativeFrechet R π X v) ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change π.action (k : G) (lieDerivativeFrechet R π X v) ∈ T
    rw [action_lieDerivativeFrechet (k : G) (smooth hv)]
    exact hmemT _ (action_mem_orbitSpan ρK k v) _
  exact Submodule.finiteDimensional_of_le hle

end HarishChandraSpace

/-- The action of `K` on `V_K ∩ V^∞` by restriction of `π`. -/
def harishChandraKAction : Representation ℂ R.maximalCompact (harishChandraSpace R π) where
  toFun k := (π.linearRepresentation (k : G)).restrict fun _ hx =>
    HarishChandraSpace.action_mem k hx
  map_one' := by
    ext x
    simp
  map_mul' k k' := by
    ext x
    simp

/-- `ρ(k) x = π(k) x`. -/
@[simp] theorem coe_harishChandraKAction (k : R.maximalCompact)
    (x : harishChandraSpace R π) :
    (harishChandraKAction R π k x : π.Space) = π.action (k : G) x :=
  rfl

/-- The derivative `dπ(X)` restricted to `V_K ∩ V^∞`, a complex-linear endomorphism. -/
def harishChandraLieOperator (X : R.lieAlgebra) : Module.End ℂ (harishChandraSpace R π) where
  toFun x := ⟨lieDerivativeFrechet R π X x, HarishChandraSpace.lieDerivative_mem X x.2⟩
  map_add' x y := Subtype.ext (lieDerivativeFrechet_add (HarishChandraSpace.smooth x.2)
    (HarishChandraSpace.smooth y.2) X)
  map_smul' c x := Subtype.ext (lieDerivativeFrechet_smul (HarishChandraSpace.smooth x.2) c X)

/-- The operator is `dπ(X)` on underlying vectors. -/
@[simp] theorem coe_harishChandraLieOperator (X : R.lieAlgebra)
    (x : harishChandraSpace R π) :
    (harishChandraLieOperator R π X x : π.Space) = lieDerivativeFrechet R π X x :=
  rfl

/-- `X ↦ dπ(X)` on `V_K ∩ V^∞`, real linear in `X`. -/
def harishChandraRealDerivative :
    R.lieAlgebra →ₗ[ℝ] Module.End ℂ (harishChandraSpace R π) where
  toFun := harishChandraLieOperator R π
  map_add' X Y := LinearMap.ext fun x =>
    Subtype.ext (lieDerivativeFrechet_add_left (HarishChandraSpace.smooth x.2) X Y)
  map_smul' c X := LinearMap.ext fun x =>
    Subtype.ext (lieDerivativeFrechet_smul_left (HarishChandraSpace.smooth x.2) c X)

/-- `X ↦ dπ(X)` on `V_K ∩ V^∞` respects brackets (`lieDerivativeFrechet_lie`). -/
theorem harishChandraRealDerivative_lie (X Y : R.lieAlgebra) :
    harishChandraRealDerivative R π ⁅X, Y⁆ =
      harishChandraRealDerivative R π X * harishChandraRealDerivative R π Y -
        harishChandraRealDerivative R π Y * harishChandraRealDerivative R π X :=
  LinearMap.ext fun x =>
    Subtype.ext (lieDerivativeFrechet_lie (HarishChandraSpace.smooth x.2) X Y)

/-- The complex-linear extension `z ⊗ X ↦ z • dπ(X)` to `𝔤_ℂ = ℂ ⊗_ℝ 𝔤`. -/
def harishChandraComplexDerivative :
    R.complexLieAlgebra →ₗ[ℂ] Module.End ℂ (harishChandraSpace R π) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ _ (harishChandraRealDerivative R π))

/-- `z ⊗ X ↦ z • dπ(X)`. -/
theorem harishChandraComplexDerivative_tmul (z : ℂ) (X : R.lieAlgebra) :
    harishChandraComplexDerivative R π (z ⊗ₜ X) = z • harishChandraRealDerivative R π X := by
  simp [harishChandraComplexDerivative]

/-- **The action of `𝔤_ℂ` on `V_K ∩ V^∞`**: the complex-linear extension of `X ↦ dπ(X)` is a
homomorphism of complex Lie algebras, since `X ↦ dπ(X)` is a homomorphism of real Lie
algebras (`harishChandraRealDerivative_lie`). -/
def harishChandraLieAction :
    R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π) :=
  { harishChandraComplexDerivative R π with
    map_lie' := by
      intro x y
      rw [LinearMap.toFun_eq_coe]
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ =>
        simp only [LieRing.of_associative_ring_bracket] at h₁ h₂ ⊢
        erw [add_lie x₁ x₂ y]
        rw [map_add, h₁, h₂, map_add, add_mul, mul_add]
        abel
      | tmul z X =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ =>
          simp only [LieRing.of_associative_ring_bracket] at h₁ h₂ ⊢
          erw [lie_add]
          rw [map_add, h₁, h₂, map_add, add_mul, mul_add]
          abel
        | tmul w Y =>
          rw [LieAlgebra.ExtendScalars.bracket_tmul, harishChandraComplexDerivative_tmul,
            harishChandraComplexDerivative_tmul, harishChandraComplexDerivative_tmul]
          simp only [LieRing.of_associative_ring_bracket]
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm w z,
            harishChandraRealDerivative_lie R π]
          exact smul_sub (z * w) _ _ }

/-- `dπ(z ⊗ X) = z • dπ(X)`. -/
theorem harishChandraLieAction_tmul (z : ℂ) (X : R.lieAlgebra) :
    harishChandraLieAction R π (z ⊗ₜ X) = z • harishChandraLieOperator R π X :=
  harishChandraComplexDerivative_tmul R π z X

/-- A linear form on `V_K ∩ V^∞` agrees on a finite-dimensional subspace with a continuous
linear form on `π.Space` (Hahn–Banach, `SeparatingDual.dualMap_surjective_iff`). -/
theorem exists_strongDual_eq_on_harishChandraSpace (P : Submodule ℂ (harishChandraSpace R π))
    [FiniteDimensional ℂ P] (ℓ : harishChandraSpace R π →ₗ[ℂ] ℂ) :
    ∃ f : StrongDual ℂ π.Space, ∀ x ∈ P, f x = ℓ x := by
  let ι : P →ₗ[ℂ] π.Space := (harishChandraSpace R π).subtype ∘ₗ P.subtype
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨f, hf⟩ := (SeparatingDual.dualMap_surjective_iff (R := ℂ)).mpr hι (ℓ ∘ₗ P.subtype)
  refine ⟨f, fun x hx => ?_⟩
  have := LinearMap.congr_fun hf ⟨x, hx⟩
  simpa [ι] using this

/-- **The restricted actions form a `(𝔤_ℂ, K)`-module.** -/
theorem isGKModule_harishChandra :
    R.IsGKModule (harishChandraKAction R π) (harishChandraLieAction R π) := by
  set ρ := harishChandraKAction R π
  set ρK := π.linearRepresentation.comp R.maximalCompact.subtype
  let T : ρ.IntertwiningMap ρK :=
    { toLinearMap := (harishChandraSpace R π).subtype
      isIntertwining' := fun _ => rfl }
  have hfin : ∀ x : harishChandraSpace R π, IsFiniteVector ρ x := fun x =>
    (isFiniteVector_map_iff T Subtype.val_injective x).mp (HarishChandraSpace.kFinite x.2)
  refine ⟨hfin, ?_, ?_, ?_⟩
  · intro x ℓ
    have : FiniteDimensional ℂ (orbitSpan ρ x) := hfin x
    obtain ⟨f, hf⟩ := exists_strongDual_eq_on_harishChandraSpace R π (orbitSpan ρ x) ℓ
    have hc : Continuous fun k : R.maximalCompact => f (π.action (k : G) x) :=
      f.continuous.comp ((continuous_action_of_mem (HarishChandraSpace.smooth x.2)).comp
        continuous_subtype_val)
    refine hc.congr fun k => ?_
    exact hf _ (action_mem_orbitSpan ρ k x)
  · rintro γ _ ⟨hγ0, Y, rfl, hγ⟩ x ℓ
    set P : Submodule ℂ (harishChandraSpace R π) :=
      orbitSpan ρ x ⊔ Submodule.span ℂ {harishChandraLieOperator R π Y x}
    have : FiniteDimensional ℂ (orbitSpan ρ x) := hfin x
    have : FiniteDimensional ℂ P := inferInstance
    obtain ⟨f, hf⟩ := exists_strongDual_eq_on_harishChandraSpace R π P ℓ
    have h := hasDerivAt_action_of_hasDerivAt_toUnits (HarishChandraSpace.smooth x.2) f
      (γ := fun t => (γ t : G)) (by simp [hγ0]) hγ
    have h1 : (fun t => ℓ (ρ (γ t) x)) = fun t => f (π.action (γ t : G) x) := by
      funext t
      exact (hf _ (Submodule.mem_sup_left (action_mem_orbitSpan ρ (γ t) x))).symm
    have h2 : ℓ (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ Y) x) =
        f (lieDerivativeFrechet R π Y x) := by
      rw [harishChandraLieAction_tmul, one_smul]
      exact (hf _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))).symm
    rw [h1, h2]
    exact h
  · intro k X x
    induction X using TensorProduct.inductionOn with
    | add X₁ X₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | tmul z Y =>
      change ρ k (harishChandraLieAction R π (z ⊗ₜ Y) x) =
        harishChandraLieAction R π (R.pairAdjoint k (z ⊗ₜ Y)) (ρ k x)
      rw [RealReductiveGroup.pairAdjoint_tmul, harishChandraLieAction_tmul,
        harishChandraLieAction_tmul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
      congr 1
      apply Subtype.ext
      change π.action (k : G) (lieDerivativeFrechet R π Y x) =
        lieDerivativeFrechet R π (R.maximalCompactAdjoint k Y) (π.action (k : G) x)
      rw [action_lieDerivativeFrechet (k : G) (HarishChandraSpace.smooth x.2)]
      rfl

/-- **Every Fréchet representation of a linear real reductive group has a Harish-Chandra
module**: `harishChandraKAction` and `harishChandraLieAction` satisfy
`IsHarishChandraModuleOf`. -/
theorem isHarishChandraModuleOf_harishChandra :
    IsHarishChandraModuleOf R π (harishChandraKAction R π) (harishChandraLieAction R π) :=
  ⟨fun _ _ => rfl, fun X x => by rw [harishChandraLieAction_tmul, one_smul]; rfl,
    isGKModule_harishChandra R π⟩

/-- **`HarishChandraModuleExistsStatement` holds.** -/
theorem harishChandraModuleExists : HarishChandraModuleExistsStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R π
  exact ⟨_, _, isHarishChandraModuleOf_harishChandra R π⟩

end Langlands.RealReductive
