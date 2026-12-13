import Langlands.Representation.RealReductive.Vogan.CompactTypes
import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor
import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.RealReductive.CartanRootCharacterContinuous

/-! # Representative functions in the relative cohomology construction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "𝔨" => R.kAlgebra

/-- The compact group and its Lie algebra act by the adjoint representations
on the full complex Lie algebra. -/
abbrev adjointModule : ModuleRep.{v, u, u} R.compactPair where
  Space := L
  groupAction := R.pairAdjoint
  lieAction := (LieAlgebra.ad ℂ L).comp R.kAlgebra.incl
  isGKModule := by
    refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X h x ℓ => ?_, fun k X x => ?_⟩
    · change Module.Finite ℂ (FiniteVectors.orbitSpan R.pairAdjoint x)
      infer_instance
    · have h := (R.continuous_apply_complexAdjoint ℓ x).comp
        (continuous_subtype_val (p := fun g => g ∈ R.maximalCompact))
      exact h
    · exact R.harishChandraPair_isCompatible.hasDerivAt_ad γ X h x ℓ
    · exact R.pairAdjoint_lie k X x

private abbrev prodModule (E F : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
    [FiniteDimensional ℂ F.Space] : ModuleRep.{v, u, u} R.compactPair where
  Space := E.Space × F.Space
  groupAction := E.groupAction.prod F.groupAction
  lieAction := {
    toFun X := (E.lieAction X).prodMap (F.lieAction X)
    map_add' X Y := by ext <;> simp
    map_smul' c X := by ext <;> simp
    map_lie' := by
      intro X Y
      ext <;> simp [LieRing.of_associative_ring_bracket] }
  isGKModule := by
    have he (ℓ : Module.Dual ℂ (E.Space × F.Space)) (a : E.Space) (b : F.Space) :
        ℓ (a, b) = (ℓ.comp (LinearMap.inl ℂ E.Space F.Space)) a +
          (ℓ.comp (LinearMap.inr ℂ E.Space F.Space)) b := by
      simp [← map_add]
    refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X h x ℓ => ?_, fun k X x => ?_⟩
    · unfold FiniteVectors.IsFiniteVector
      infer_instance
    · change Continuous fun k => ℓ (E.groupAction k x.1, F.groupAction k x.2)
      simp only [he]
      exact (E.isGKModule.2.1 _ _).add (F.isGKModule.2.1 _ _)
    · change HasDerivAt (fun t => ℓ (E.groupAction (γ t) x.1, F.groupAction (γ t) x.2))
        (ℓ (E.lieAction X x.1, F.lieAction X x.2)) 0
      simp only [he]
      exact (E.isGKModule.2.2.1 γ X h _ _).fun_add (F.isGKModule.2.2.1 γ X h _ _)
    · exact Prod.ext (E.isGKModule.2.2.2 k X x.1) (F.isGKModule.2.2.2 k X x.2)

variable (V : Type w) [AddCommGroup V] [Module ℂ V]

/-- Vector-valued representative functions on the maximal compact subgroup,
presented as coefficients of finite-dimensional compact pair modules. -/
def functions : Submodule ℂ (K → V) where
  carrier := {f | ∃ (E : ModuleRep.{v, u, u} R.compactPair) (_ : FiniteDimensional ℂ E.Space)
    (p : E.Space →ₗ[ℂ] V) (x : E.Space), ∀ k, f k = p (E.groupAction k x)}
  zero_mem' := ⟨adjointModule R, inferInstance, 0, 0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨E, _, p, x, hp⟩ ⟨F, _, q, y, hq⟩
    refine ⟨prodModule R E F, inferInstance, p.coprod q, (x, y), fun k => ?_⟩
    rw [Pi.add_apply, hp, hq]
    rfl
  smul_mem' := by
    rintro c f ⟨E, _, p, x, hp⟩
    refine ⟨E, inferInstance, c • p, x, fun k => ?_⟩
    rw [Pi.smul_apply, hp]
    rfl

variable {R V}

/-- Coefficients as a linear map in the orbit vector. -/
def coeff (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space] (p : E.Space →ₗ[ℂ] V) :
    E.Space →ₗ[ℂ] functions R V where
  toFun x := ⟨fun k => p (E.groupAction k x), E, inferInstance, p, x, fun _ => rfl⟩
  map_add' x y := Subtype.ext (funext fun k => by simp)
  map_smul' c x := Subtype.ext (funext fun k => by simp)

@[simp] theorem coeff_apply (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
    (p : E.Space →ₗ[ℂ] V)
    (x : E.Space) (k : K) : (coeff E p x).val k = p (E.groupAction k x) := rfl

theorem exists_coeff (f : functions R V) :
    ∃ (E : ModuleRep.{v, u, u} R.compactPair) (_ : FiniteDimensional ℂ E.Space)
      (p : E.Space →ₗ[ℂ] V) (x : E.Space), f = coeff E p x := by
  obtain ⟨E, hE, p, x, hp⟩ := f.property
  exact ⟨E, hE, p, x, Subtype.ext (funext hp)⟩

variable (R V) in
/-- Right translation of representative functions. -/
def rightAction : Representation ℂ K (functions R V) where
  toFun k := {
    toFun f := ⟨fun l => f.val (l * k), by
      obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
      exact ⟨E, inferInstance, p, E.groupAction k x, fun l => by simp⟩⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun l => congrArg f.val (mul_one l))
  map_mul' k l := LinearMap.ext fun f =>
    Subtype.ext (funext fun m => congrArg f.val (mul_assoc m k l).symm)

@[simp] theorem rightAction_apply (k : K) (f : functions R V) (l : K) :
    (rightAction R V k f).val l = f.val (l * k) := rfl

theorem rightAction_coeff (k : K) (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
    (p : E.Space →ₗ[ℂ] V) (x : E.Space) :
    rightAction R V k (coeff E p x) = coeff E p (E.groupAction k x) := by
  exact Subtype.ext (funext fun l => by simp)

theorem rightAction_finite (f : functions R V) : FiniteVectors.IsFiniteVector (rightAction R V) f := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  have h : FiniteVectors.orbitSpan (rightAction R V) (coeff E p x) ≤ LinearMap.range (coeff E p) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨E.groupAction k x, (rightAction_coeff k E p x).symm⟩
  exact Submodule.finiteDimensional_of_le h

theorem continuous_rightAction (f : functions R V) (ℓ : Module.Dual ℂ (functions R V)) :
    Continuous fun k => ℓ (rightAction R V k f) := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  simp only [rightAction_coeff]
  exact E.isGKModule.2.1 x (ℓ.comp (coeff E p))

/-! ## Differentiating translations -/

private def IsDifferential (τ : K → K → K) (f : functions R V)
    (D : 𝔨 →ₗ[ℂ] functions R V) : Prop :=
  ∀ (γ : ℝ → K) (X : 𝔨), R.IsPairTangent γ X → ∀ (k : K) (ℓ : Module.Dual ℂ V),
    HasDerivAt (fun t => ℓ (f.val (τ (γ t) k))) (ℓ ((D X).val k)) 0

private theorem IsDifferential.unique {τ : K → K → K} {f : functions R V}
    {D D' : 𝔨 →ₗ[ℂ] functions R V} (h : IsDifferential τ f D)
    (h' : IsDifferential τ f D') : D = D' := by
  apply LinearMap.ext
  intro X
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.mem_ker]
  refine RealReductiveGroup.mem_of_forall_isPairTangent (R := R) (fun γ Y hY => ?_) X
  change D Y - D' Y = 0
  rw [sub_eq_zero]
  refine Subtype.ext (funext fun k => ?_)
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  exact (h γ Y hY k ℓ).unique (h' γ Y hY k ℓ)

private def differential (τ : K → K → K) (h : ∀ f : functions R V, ∃ D, IsDifferential τ f D) :
    𝔨 →ₗ[ℂ] Module.End ℂ (functions R V) :=
  LinearMap.flip ({
    toFun f := (h f).choose
    map_add' f g := by
      refine (h (f + g)).choose_spec.unique ?_
      intro γ X hX k ℓ
      simpa only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, map_add] using
        ((h f).choose_spec γ X hX k ℓ).fun_add ((h g).choose_spec γ X hX k ℓ)
    map_smul' c f := by
      refine (h (c • f)).choose_spec.unique ?_
      intro γ X hX k ℓ
      simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, map_smul]
      exact ((h f).choose_spec γ X hX k ℓ).const_smul c
  } : functions R V →ₗ[ℂ] 𝔨 →ₗ[ℂ] functions R V)

variable (E : ModuleRep.{v, u, u} R.compactPair) [FiniteDimensional ℂ E.Space]
  (p : E.Space →ₗ[ℂ] V) (x : E.Space)

private def leftCoeff : 𝔨 →ₗ[ℂ] functions R V where
  toFun X := coeff E (p.comp (E.lieAction (-X))) x
  map_add' X Y := Subtype.ext (funext fun k => by simp; exact add_comm _ _)
  map_smul' c X := Subtype.ext (funext fun k => by simp [← smul_neg])

private theorem leftCoeff_spec : IsDifferential (fun g k => g⁻¹ * k) (coeff E p x)
    (leftCoeff E p x) := by
  intro γ X hX k ℓ
  simp only [coeff_apply, map_mul, Module.End.mul_apply]
  exact E.isGKModule.2.2.1 (fun t => (γ t)⁻¹) (-X) (R.isPairTangent_inv hX)
    (E.groupAction k x) (ℓ.comp p)

private theorem rightCoeff_spec : IsDifferential (fun g k => k * g) (coeff E p x)
    ((coeff E p).comp (E.lieAction.toLinearMap.flip x)) := by
  intro γ X hX k ℓ
  simp only [coeff_apply, map_mul, Module.End.mul_apply]
  exact E.isGKModule.2.2.1 γ X hX x ((ℓ.comp p).comp (E.groupAction k))

variable (R V) in
private def leftLinear : 𝔨 →ₗ[ℂ] Module.End ℂ (functions R V) :=
  differential (fun g k => g⁻¹ * k) (by
    intro f
    obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
    exact ⟨_, leftCoeff_spec E p x⟩)

variable (R V) in
private def rightLinear : 𝔨 →ₗ[ℂ] Module.End ℂ (functions R V) :=
  differential (fun g k => k * g) (by
    intro f
    obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
    exact ⟨_, rightCoeff_spec E p x⟩)

private theorem differential_eq {τ : K → K → K} {h : ∀ f : functions R V, ∃ D, IsDifferential τ f D}
    {f : functions R V} {D : 𝔨 →ₗ[ℂ] functions R V} (hd : IsDifferential τ f D) (X : 𝔨) :
    differential τ h X f = D X :=
  DFunLike.congr_fun ((h f).choose_spec.unique hd) X

private theorem leftLinear_coeff (X : 𝔨) :
    leftLinear R V X (coeff E p x) = coeff E (p.comp (E.lieAction (-X))) x := by
  unfold leftLinear
  rw [differential_eq (leftCoeff_spec E p x)]
  rfl

private theorem rightLinear_coeff (X : 𝔨) :
    rightLinear R V X (coeff E p x) = coeff E p (E.lieAction X x) := by
  unfold rightLinear
  rw [differential_eq (rightCoeff_spec E p x)]
  rfl

variable (R V) in
/-- The differential of left translation, using the inverse in the argument. -/
def leftLie : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ (functions R V) where
  toLinearMap := leftLinear R V
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro f
    obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
    simp [LieRing.of_associative_ring_bracket, leftLinear_coeff]
    exact Subtype.ext (funext fun k => by simp)

variable (R V) in
/-- The differential of right translation. -/
def rightLie : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ (functions R V) where
  toLinearMap := rightLinear R V
  map_lie' := by
    intro X Y
    apply LinearMap.ext
    intro f
    obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
    simp [LieRing.of_associative_ring_bracket, rightLinear_coeff]

theorem leftLie_coeff (X : 𝔨) :
    leftLie R V X (coeff E p x) = coeff E (p.comp (E.lieAction (-X))) x :=
  leftLinear_coeff E p x X

theorem rightLie_coeff (X : 𝔨) :
    rightLie R V X (coeff E p x) = coeff E p (E.lieAction X x) :=
  rightLinear_coeff E p x X

variable (R V) in
/-- The compact pair module given by right translation. -/
abbrev rightModule : ModuleRep R.compactPair where
  Space := functions R V
  groupAction := rightAction R V
  lieAction := rightLie R V
  isGKModule := by
    refine ⟨rightAction_finite, continuous_rightAction, ?_, ?_⟩
    · intro γ X hX f ℓ
      obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
      simp only [rightAction_coeff, rightLie_coeff]
      exact E.isGKModule.2.2.1 γ X hX x (ℓ.comp (coeff E p))
    · intro k X f
      obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
      simp only [rightAction_coeff, rightLie_coeff, E.isGKModule.2.2.2]

theorem leftLie_rightAction (X : 𝔨) (k : K) (f : functions R V) :
    leftLie R V X (rightAction R V k f) = rightAction R V k (leftLie R V X f) := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  simp only [rightAction_coeff, leftLie_coeff]

theorem leftLie_rightLie (X Y : 𝔨) (f : functions R V) :
    leftLie R V X (rightLie R V Y f) = rightLie R V Y (leftLie R V X f) := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  simp only [rightLie_coeff, leftLie_coeff]

/-- The two differentials at a point differ by the adjoint action and a sign. -/
theorem leftLie_ad_apply (X : 𝔨) (f : functions R V) (k : K) :
    (leftLie R V (R.compactPair.ad k X) f).val k = -(rightLie R V X f).val k := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  simp [leftLie_coeff, rightLie_coeff, E.isGKModule.2.2.2]

end Langlands.RealReductive.Zuckerman
