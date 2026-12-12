import Langlands.Representation.RealReductive.EulerPoincareCartanQuotient
import Langlands.Representation.RealReductive.ExteriorAdjointRepresentation
import Langlands.Representation.RealReductive.HarishChandraTensoring
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.Archimedean.RelativeCohomologyTensorIntertwiners

/-!
# Compact intertwiners and the relative cochains

The tensor cochain equivalence evaluates a cochain on Lie algebra representatives of
a tangent wedge and contracts its finite-dimensional coefficient against a dual vector.
This identifies the cochain twist with postcomposition on the Harish-Chandra module
and precomposition on the tensor of the tangent exterior power and the dual coefficient.
-/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "P" => R.harishChandraPair
local notation "𝔨" => R.harishChandraPair.kAlgebra.toSubmodule
local notation "Q" => R.complexLieAlgebra ⧸ R.harishChandraPair.kAlgebra.toSubmodule

/-- Every scalar coefficient of the compact action on a tangent exterior power is continuous. -/
theorem continuous_tangentExteriorAction_coefficient (q : ℕ) (z : ⋀[ℂ]^q Q)
    (l : Module.Dual ℂ (⋀[ℂ]^q Q)) : Continuous fun k => l ((P).tangentExteriorAction q k z) := by
  let m := (𝔨).mkQ
  let M := exteriorPower.map q m
  obtain ⟨z, rfl⟩ := exteriorPower.map_surjective (n := q) (𝔨).mkQ_surjective z
  have h (k : K) :
      (P).tangentExteriorAction q k ∘ₗ M = M ∘ₗ R.exteriorAdjoint q (k : G) := by
    change exteriorPower.map q ((P).tangentAction k) ∘ₗ exteriorPower.map q m =
      exteriorPower.map q m ∘ₗ
        exteriorPower.map q (R.complexAdjointUnits (k : G) : Module.End ℂ L)
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1
  have hc := (R.continuous_exteriorAdjoint_coefficient q z (l.comp M)).comp
    (continuous_subtype_val : Continuous ((↑) : K → G))
  convert hc using 1
  funext k
  exact congrArg l (LinearMap.congr_fun (h k) z)

/-- The tangent exterior power vanishes above the dimension of the tangent quotient. -/
theorem subsingleton_tangentExteriorPower (q : ℕ) (hq : Module.finrank ℂ Q < q) :
    Subsingleton (⋀[ℂ]^q Q) := by
  apply (Module.finrank_zero_iff (R := ℂ)).mp
  rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hq]

/-- The relative cochains vanish in degrees above the dimension of the complex Lie algebra. -/
theorem subsingleton_cochains_above_lieDimension {E : Type w} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ K E) (π : L →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ)
    (hq : Module.finrank ℂ L < q) : Subsingleton ((P).cochains ρ π q) := by
  have : Subsingleton (⋀[ℂ]^q L) := by
    apply (Module.finrank_zero_iff (R := ℂ)).mp
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hq]
  refine ⟨fun f g => Subtype.ext (exteriorPower.alternatingMapLinearEquiv.injective ?_)⟩
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The scalar coefficients of the compact action on the source of tensor cochain intertwiners. -/
theorem continuous_tangentExteriorDual_coefficient {W : Type w₂} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (τ : Representation ℂ K W)
    (hτ : ∀ (x : W) (l : Module.Dual ℂ W), Continuous fun k => l (τ k x)) (q : ℕ)
    (z : (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W)
    (l : Module.Dual ℂ ((⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W)) :
    Continuous fun k =>
      l (Representation.tprod ((P).tangentExteriorAction q) τ.dual k z) := by
  exact (Langlands.Representation.HasContinuousFiniteOrbits.tprod
    (ρ := (P).tangentExteriorAction q) (σ := τ.dual)
    ⟨fun x => inferInstanceAs (FiniteDimensional ℂ (FiniteVectors.orbitSpan _ x)),
      continuous_tangentExteriorAction_coefficient R q⟩
    ⟨fun x => inferInstanceAs (FiniteDimensional ℂ (FiniteVectors.orbitSpan _ x)),
      continuous_dual_coefficients τ hτ⟩).2 z l

end Langlands.RealReductive

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W))
  (hP : P.IsCompatible)
  (hρτ : ∀ γ Y, P.IsTangent γ Y → ∀ (v : V ⊗[ℂ] W) (l : Module.Dual ℂ (V ⊗[ℂ] W)),
    HasDerivAt (fun t => l ((ρ.tprod τ) (γ t) v)) (l (π Y v)) 0)

local notation "𝔨" => P.kAlgebra.toSubmodule
local notation "Q" => L ⧸ P.kAlgebra.toSubmodule
local notation "C(" q ")" => P.cochains (ρ.tprod τ) π q
local notation "α(" q ")" => Representation.tprod (P.tangentExteriorAction q) τ.dual
local notation "e(" q ")" => P.tensorCochainsEquivTangentIntertwiners ρ τ π hP hρτ q

private def contractTensor (l : Module.Dual ℂ W) : V ⊗[ℂ] W →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id l

omit [FiniteDimensional ℂ W] in
private theorem contractTensor_tmul (l : Module.Dual ℂ W) (v : V) (f : W) :
    contractTensor l (v ⊗ₜ[ℂ] f) = l f • v := by
  simp [contractTensor]

private theorem tensorCochainsEquiv_apply (q : ℕ)
    (c : C(q)) (x : Fin q → L) (l : Module.Dual ℂ W) :
    e(q) c (exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (x i)) ⊗ₜ[ℂ] l) =
      contractTensor l (c.val x) := by
  let e₀ := P.cochainsEquivTangentIntertwiners hP hρτ q
  have he : e₀ c (exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (x i))) = c.val x :=
    congrArg (fun z : C(q) => z.val x) (e₀.symm_apply_apply c)
  let J : V ⊗[ℂ] W ≃ₗ[ℂ] (Module.Dual ℂ W →ₗ[ℂ] V) :=
    TensorProduct.comm ℂ V W ≪≫ₗ
      TensorProduct.congr (Module.evalEquiv ℂ W) (LinearEquiv.refl ℂ V) ≪≫ₗ
      dualTensorHomEquiv ℂ (Module.Dual ℂ W) V
  change J (e₀ c (exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (x i)))) l = _
  rw [he]
  generalize c.val x = z
  induction z using TensorProduct.inductionOn with
  | tmul v f => simp [J, contractTensor_tmul]
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']

omit [FiniteDimensional ℂ W] in
private theorem contractTensor_map (I : Module.End ℂ V) (A : Module.End ℂ W)
    (l : Module.Dual ℂ W) (z : V ⊗[ℂ] W) :
    contractTensor l (TensorProduct.map I A z) =
      I (contractTensor (Module.Dual.transpose A l) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul v f =>
    simp only [TensorProduct.map_tmul, contractTensor_tmul, Module.Dual.transpose_apply, map_smul]
    rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Under the cochain equivalence, the twist on the source is the tangent quotient twist
on the exterior factor and the transpose of the finite coefficient twist on the dual factor. -/
theorem tensorCochainsEquivTangentIntertwiners_conj_apply (q : ℕ)
    (D : Module.End ℂ L) (hD : 𝔨 ≤ (𝔨).comap D)
    (I : Module.End ℂ V) (A : Module.End ℂ W) (T : Module.End ℂ (C(q)))
    (hT : ∀ c x, (T c).val x = TensorProduct.map I A (c.val (fun i => D (x i))))
    (f : (α(q)).IntertwiningMap ρ) (z : (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W) :
    (e(q)).conj T f z =
      I (f (TensorProduct.map (exteriorPower.map q ((𝔨).mapQ 𝔨 D hD))
        (Module.Dual.transpose A) z)) := by
  let e := e(q)
  obtain ⟨c, rfl⟩ := e.surjective f
  let S := TensorProduct.map (exteriorPower.map q ((𝔨).mapQ 𝔨 D hD))
    (Module.Dual.transpose A)
  have h : (e (T c)).toLinearMap = I ∘ₗ (e c).toLinearMap ∘ₗ S := by
    apply TensorProduct.ext'
    intro y l
    let m : (⋀[ℂ]^q Q) →ₗ[ℂ] (⋀[ℂ]^q Q) ⊗[ℂ] Module.Dual ℂ W :=
      (TensorProduct.mk ℂ _ _).flip l
    suffices (e (T c)).toLinearMap ∘ₗ m = (I ∘ₗ (e c).toLinearMap ∘ₗ S) ∘ₗ m from
      LinearMap.congr_fun this y
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    obtain ⟨x, rfl⟩ := Function.Surjective.piMap (fun _ : Fin q => (𝔨).mkQ_surjective) x
    change e (T c) (exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (x i)) ⊗ₜ[ℂ] l) =
      I (e c (S (exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (x i)) ⊗ₜ[ℂ] l)))
    have hS : S (exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (x i)) ⊗ₜ[ℂ] l) =
        exteriorPower.ιMulti ℂ q (fun i => (𝔨).mkQ (D (x i))) ⊗ₜ[ℂ]
          Module.Dual.transpose A l := by
      rw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
      rfl
    rw [hS, tensorCochainsEquiv_apply, tensorCochainsEquiv_apply, hT, contractTensor_map]
  change (e.conj T (e c)) z = I (e c (S z))
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun h z

end Langlands.Archimedean.HarishChandraPair
