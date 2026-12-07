import Langlands.Shimura.Unitary.HarrisUnitaryCompactHighestVectors
import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientVectors
import Langlands.Representation.Archimedean.ExteriorPowerDerivation
import Langlands.Representation.Archimedean.RelativeCohomologyTangent

/-! # The compact Lie algebra action on the tangent quotient and its differentials -/

noncomputable section

open Module
open scoped BigOperators TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Differentials of tensor products and contragredients -/

section General

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- **Product rule.** If two representations have weak derivatives `A` and `B` along a curve
through `1`, their tensor product has weak derivative `A ⊗ 1 + 1 ⊗ B`. -/
theorem hasDerivAt_tprod_of_hasDerivAt [FiniteDimensional ℂ W] (σ : Representation ℂ G V)
    (τ : Representation ℂ G W) (γ : ℝ → G) (h0 : γ 0 = 1) (A : Module.End ℂ V)
    (B : Module.End ℂ W)
    (hσ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (σ (γ t) v)) (ℓ (A v)) 0)
    (hτ : ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (τ (γ t) w)) (ℓ (B w)) 0)
    (u : V ⊗[ℂ] W) (Λ : V ⊗[ℂ] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => Λ ((σ.tprod τ) (γ t) u)) (Λ ((A.rTensor W + B.lTensor V) u)) 0 := by
  induction u using TensorProduct.induction_on with
  | zero =>
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | tmul x y =>
    have h := hasDerivAt_tmul (a := fun s => σ (γ s) x) (b := fun s => τ (γ s) y)
      (a' := A x) (b' := B y) (fun ℓ => hσ x ℓ) (fun ℓ => hτ y ℓ) Λ
    simp only [h0, map_one, Module.End.one_apply] at h
    simpa [Representation.tprod_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] using h
  | add u u' hu hu' =>
    simp only [map_add]
    exact hu.add hu'

/-- If the operators along the inverse curve have weak derivative `-A`, the contragredient has
weak derivative the negative transpose of `A`. -/
theorem hasDerivAt_dual_of_hasDerivAt_inv [FiniteDimensional ℂ V] (σ : Representation ℂ G V)
    (γ : ℝ → G) (A : Module.End ℂ V)
    (hσ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (σ (γ t)⁻¹ v)) (ℓ (-A v)) 0)
    (f : Module.Dual ℂ V) (Λ : Module.Dual ℂ V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => Λ (σ.dual (γ t) f)) (Λ (-(A.dualMap f))) 0 := by
  obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ V).surjective Λ
  have h := hσ v f
  simpa [Representation.dual_apply, Module.Dual.transpose, LinearMap.dualMap_apply] using h

end General

section Transport

variable {G : Type*} [Group G] {V W V' : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W]
  [Module ℂ W] [AddCommMonoid V'] [Module ℂ V']

/-- The transport of a representation along a linear equivalence. -/
def transportRepresentation (e : V ≃ₗ[ℂ] V')
    (σ : Representation ℂ G V) : Representation ℂ G V' where
  toFun g := e.conj (σ g)
  map_one' := by
    refine LinearMap.ext fun w => ?_
    rw [map_one]
    exact e.apply_symm_apply w
  map_mul' g h := by
    refine LinearMap.ext fun w => ?_
    rw [map_mul]
    change e (σ g (σ h (e.symm w))) = e (σ g (e.symm (e (σ h (e.symm w)))))
    rw [LinearEquiv.symm_apply_apply]

theorem transportRepresentation_apply {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (e : V ≃ₗ[ℂ] V') (σ : Representation ℂ G V) (g : G) (w : V') :
    transportRepresentation e σ g w = e (σ g (e.symm w)) :=
  rfl

/-- The identification `V ⊗ W ≅ V' ⊗ W` induced by `e : V ≅ V'` intertwines `σ ⊗ τ` with the
transport of `σ` tensored with `τ`. -/
theorem congr_tprod_transportRepresentation {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (e : V ≃ₗ[ℂ] V') (σ : Representation ℂ G V) (τ : Representation ℂ G W) (g : G)
    (u : V ⊗[ℂ] W) :
    TensorProduct.congr e (LinearEquiv.refl ℂ W) ((σ.tprod τ) g u) =
      ((transportRepresentation e σ).tprod τ) g (TensorProduct.congr e (LinearEquiv.refl ℂ W) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
    simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, transportRepresentation_apply, LinearEquiv.symm_apply_apply]
  | add u u' hu hu' => simp only [map_add, hu, hu']

/-- Transport along a linear equivalence conjugates weak derivatives. -/
theorem hasDerivAt_transportRepresentation
    (e : V ≃ₗ[ℂ] V') (σ : Representation ℂ G V) (γ : ℝ → G) (A : Module.End ℂ V)
    (hσ : ∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (σ (γ t) v)) (ℓ (A v)) 0)
    (w : V') (ℓ : V' →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (transportRepresentation e σ (γ t) w)) (ℓ (e.conj A w)) 0 :=
  hσ (e.symm w) (ℓ.comp (e : V →ₗ[ℂ] V'))

/-- Circle weight spaces of a conjugated circle action are the images of the original ones. -/
theorem circleWeightSpace_conj {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (e : V ≃ₗ[ℂ] V') (α : Circle → Module.End ℂ V) (k : ℤ) :
    circleWeightSpace (fun z => e.conj (α z)) k = (circleWeightSpace α k).map e.toLinearMap := by
  ext y
  rw [Submodule.mem_map_equiv, mem_circleWeightSpace, mem_circleWeightSpace]
  refine forall_congr' fun z => ?_
  rw [LinearEquiv.conj_apply]
  change e (α z (e.symm y)) = _ ↔ _
  constructor
  · intro h
    rw [← e.symm_apply_apply (α z (e.symm y)), h, map_smul]
  · intro h
    rw [h, map_smul, e.apply_symm_apply]

end Transport

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "𝔨" => harrisUnitaryCompactLie n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "T" => HarrisUnitaryLieAlgebra n I ⧸ (harrisUnitaryStabilizerPair n I d).kAlgebra.toSubmodule

/-! ## The tangent quotient -/

/-- The adjoint action of the compact Lie algebra on the tangent quotient `𝔲 / 𝔨`. -/
def harrisUnitaryTangentLie : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ T where
  toFun X := (Q).kAlgebra.toSubmodule.mapQ (Q).kAlgebra.toSubmodule (LieAlgebra.ad ℂ 𝔲 X)
    (fun y hy => (𝔨).lie_mem X.2 hy :
      (Q).kAlgebra.toSubmodule ≤ (Q).kAlgebra.toSubmodule.comap (LieAlgebra.ad ℂ 𝔲 X))
  map_add' X Y := by
    apply Submodule.linearMap_qext
    ext y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply]
    change Submodule.Quotient.mk ⁅(X : 𝔲) + (Y : 𝔲), y⁆ =
      Submodule.Quotient.mk ⁅(X : 𝔲), y⁆ + Submodule.Quotient.mk ⁅(Y : 𝔲), y⁆
    rw [add_lie, Submodule.Quotient.mk_add]
  map_smul' a X := by
    apply Submodule.linearMap_qext
    ext y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    change Submodule.Quotient.mk ⁅a • (X : 𝔲), y⁆ = a • Submodule.Quotient.mk ⁅(X : 𝔲), y⁆
    rw [smul_lie, Submodule.Quotient.mk_smul]
  map_lie' {X Y} := by
    apply Submodule.linearMap_qext
    ext y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
    change Submodule.Quotient.mk ⁅⁅(X : 𝔲), (Y : 𝔲)⁆, y⁆ =
      Submodule.Quotient.mk ⁅(X : 𝔲), ⁅(Y : 𝔲), y⁆⁆ - Submodule.Quotient.mk ⁅(Y : 𝔲), ⁅(X : 𝔲), y⁆⁆
    rw [lie_lie, Submodule.Quotient.mk_sub]

theorem harrisUnitaryTangentLie_apply_mkQ (X : 𝔨) (y : 𝔲) :
    harrisUnitaryTangentLie d X ((Q).kAlgebra.toSubmodule.mkQ y) =
      (Q).kAlgebra.toSubmodule.mkQ ⁅(X : 𝔲), y⁆ :=
  rfl

/-- The tangent action of the compact group has the adjoint action of the compact Lie algebra
as its weak derivative along tangent curves. -/
theorem hasDerivAt_harrisUnitaryTangentAction [Fintype I] (hn : 0 < n)
    {γ : ℝ → harrisUnitaryCompact n I d} {X : 𝔲} (hγ : (Q).IsTangent γ X) (hX : X ∈ 𝔨) (v : T)
    (ℓ : T →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ ((Q).tangentAction (γ t) v))
      (ℓ (harrisUnitaryTangentLie (n := n) d ⟨X, hX⟩ v)) 0 := by
  obtain ⟨y, rfl⟩ := (Q).kAlgebra.toSubmodule.mkQ_surjective v
  have hcomp := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := I) (d := d) hn
  exact hcomp.hasDerivAt_ad γ X hγ y (ℓ.comp (Q).kAlgebra.toSubmodule.mkQ)

/-- The action of the compact Lie algebra on an exterior power of the tangent quotient. -/
def harrisUnitaryTangentExteriorLie (q : ℕ) : 𝔨 →ₗ⁅ℂ⁆ Module.End ℂ (⋀[ℂ]^q T) :=
  (exteriorPowerLieHom (R := ℂ) (M := T) q).comp (harrisUnitaryTangentLie d)

/-- The exterior tangent action of the compact group has the derivation action as its weak
derivative along tangent curves. -/
theorem hasDerivAt_harrisUnitaryTangentExteriorAction [Fintype I] (hn : 0 < n) (q : ℕ)
    {γ : ℝ → harrisUnitaryCompact n I d} {X : 𝔲} (hγ : (Q).IsTangent γ X) (hX : X ∈ 𝔨)
    (w : ⋀[ℂ]^q T) (ℓ : ⋀[ℂ]^q T →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ ((Q).tangentExteriorAction q (γ t) w))
      (ℓ (harrisUnitaryTangentExteriorLie (n := n) d q ⟨X, hX⟩ w)) 0 := by
  have : FiniteDimensional ℂ 𝔲 :=
    inferInstanceAs (FiniteDimensional ℂ (I → Matrix (Fin n) (Fin n) ℂ))
  have hcomp := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := I) (d := d) hn
  have h0 : γ 0 = 1 := hcomp.tangent_zero γ X hγ
  exact hasDerivAt_exteriorPower_map q (fun t => (Q).tangentAction (γ t))
    (harrisUnitaryTangentLie d ⟨X, hX⟩) (by simp [h0])
    (fun v μ => hasDerivAt_harrisUnitaryTangentAction d hn hγ hX v μ) w ℓ

/-! ## Inverse curves -/

/-- The inverse of a tangent curve of the compact group is tangent to the negative vector: the
inverse of a unitary element is its image under the involution, and tangent vectors lie in the
real form, on which the involution is `-1`. -/
theorem harrisUnitaryStabilizerPair_isTangent_inv [Fintype I] (hn : 0 < n)
    {γ : ℝ → harrisUnitaryCompact n I d} {X : 𝔲} (hγ : (Q).IsTangent γ X) :
    (Q).IsTangent (fun t => (γ t)⁻¹) (-X) := by
  have hcomp := harrisUnitaryStabilizerPair_isCompatible (n := n) (I := I) (d := d) hn
  have hreal : X.matrices + harrisArchimedeanInvolution n I d X.matrices = 0 :=
    hcomp.tangent_mem_realForm γ X hγ
  have h0 : γ 0 = 1 := hcomp.tangent_zero γ X hγ
  let σ := harrisArchimedeanInvolution n I d
  let g (t : ℝ) : I → Matrix (Fin n) (Fin n) ℂ :=
    (((γ t : harrisUnitaryCompact n I d) : HarrisUnitaryGroup n I d) :
      (I → Matrix (Fin n) (Fin n) ℂ)ˣ)
  have hγ' : IsHarrisUnitaryTangent (fun t => (γ t : HarrisUnitaryGroup n I d)) X := hγ
  have hinv (t : ℝ) : ((((γ t)⁻¹ : harrisUnitaryCompact n I d) : HarrisUnitaryGroup n I d) :
      (I → Matrix (Fin n) (Fin n) ℂ)ˣ) = σ (g t) := by
    have hu := (AlgebraInvolution.mem_unitary_iff σ _).mp
      ((γ t : harrisUnitaryCompact n I d) : HarrisUnitaryGroup n I d).2
    exact Units.inv_eq_of_mul_eq_one_right hu
  let Lσ : (I → Fin n → Fin n → ℂ) →ₗ[ℝ] (I → Fin n → Fin n → ℂ) :=
    { toFun := fun F i a b => σ (fun j => Matrix.of (F j)) i a b
      map_add' := fun F G => by
        funext i a b
        have : (fun j => Matrix.of ((F + G) j)) =
            (fun j => Matrix.of (F j)) + (fun j => Matrix.of (G j)) := rfl
        simp only [this]
        change (σ.linear _) i a b = (σ.linear _) i a b + (σ.linear _) i a b
        rw [map_add]
        rfl
      map_smul' := fun r F => by
        funext i a b
        have : (fun j => Matrix.of ((r • F) j)) = r • (fun j => Matrix.of (F j)) := rfl
        simp only [this]
        change (σ.linear _) i a b = r • (σ.linear _) i a b
        rw [map_smul]
        rfl }
  have hLσc : Continuous Lσ := LinearMap.continuous_of_finiteDimensional Lσ
  let F (t : ℝ) : I → Fin n → Fin n → ℂ := fun i a b => g t i a b
  have hF : HasDerivAt F (fun i a b => X.matrices i a b) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => hγ'.2 i a b
  have hLF := (ContinuousLinearMap.mk Lσ hLσc).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
  refine ⟨?_, fun i a b => ?_⟩
  · simp [h0]
  have hc := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hLF i) a) b
  have hval : (fun t => (((((γ t)⁻¹ : harrisUnitaryCompact n I d) : HarrisUnitaryGroup n I d) :
      (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i a b) =
      fun t => (ContinuousLinearMap.mk Lσ hLσc ∘ F) t i a b := by
    funext t
    rw [hinv]
    rfl
  have hX : (ContinuousLinearMap.mk Lσ hLσc) (fun i a b => X.matrices i a b) i a b =
      (-X).matrices i a b := by
    have h := congrFun (congrFun (congrFun hreal i) a) b
    change σ X.matrices i a b = -X.matrices i a b
    simp only [Pi.add_apply, Matrix.add_apply, Pi.zero_apply, Matrix.zero_apply] at h
    linear_combination h
  change HasDerivAt (fun t => (((((γ t)⁻¹ : harrisUnitaryCompact n I d) : HarrisUnitaryGroup n I d) :
      (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i a b) ((-X).matrices i a b) 0
  rw [hval, ← hX]
  exact hc

end Langlands.Shimura
