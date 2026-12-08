import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation

/-! # Finite vectors of a coordinatewise action on a finite Hilbert product

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K ι : Type*} [Group K] [Fintype ι]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  {ρ : Representation ℂ K (PiLp 2 E)} {τ : ∀ i, Representation ℂ K (E i)}
  (hρ : ∀ k x i, ρ k x i = τ i k (x i))

local notation "V" => Subrepresentation.toSubmodule (FiniteVectors.subrepresentation ρ)
local notation "W" => (fun i => Subrepresentation.toSubmodule (FiniteVectors.subrepresentation (τ i)))

include hρ in
/-- A vector is finite for a coordinatewise action precisely when all its coordinates are
finite for their respective actions. -/
theorem isFiniteVector_piLp_iff (x : PiLp 2 E) :
    FiniteVectors.IsFiniteVector ρ x ↔ ∀ i, FiniteVectors.IsFiniteVector (τ i) (x i) := by
  let e := WithLp.linearEquiv 2 ℂ (∀ i, E i)
  let T : ρ.IntertwiningMap (piRepresentation τ) :=
    { toLinearMap := e.toLinearMap
      isIntertwining' := fun k => LinearMap.ext fun x => funext (hρ k x) }
  refine (FiniteVectors.isFiniteVector_map_iff T e.injective x).symm.trans ?_
  exact ⟨fun hx i => HarishChandraPair.IsFiniteVector.pi_apply τ hx i, isFiniteVector_pi τ⟩

/-- The finite vectors of the coordinatewise action identify with the product of the
finite vectors in each coordinate. -/
def finiteVectorsPiLpEquiv : V ≃ₗ[ℂ] (∀ i, W i) where
  toFun x i := ⟨x.val i, (isFiniteVector_piLp_iff hρ x.val).mp x.property i⟩
  invFun x := ⟨WithLp.toLp 2 fun i => (x i).val,
    (isFiniteVector_piLp_iff hρ _).mpr fun i => (x i).property⟩
  left_inv _ := Subtype.ext (PiLp.ext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext rfl

theorem finiteVectorsPiLpEquiv_apply_val (x : V) (i : ι) :
    ((finiteVectorsPiLpEquiv hρ x i) : E i) = x.val i :=
  rfl

theorem finiteVectorsPiLpEquiv_intertwines (k : K) (x : V) :
    finiteVectorsPiLpEquiv hρ (FiniteVectors.representation ρ k x) =
      piRepresentation (fun i => FiniteVectors.representation (τ i)) k
        (finiteVectorsPiLpEquiv hρ x) :=
  funext fun i => Subtype.ext (hρ k x.val i)

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (ξ : ∀ i, L →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation (τ i)).toSubmodule)

/-- Transport the componentwise Lie action to the finite vectors of the coordinatewise
group action. -/
def finiteVectorsPiLpLie : L →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (finiteVectorsPiLpEquiv hρ).symm.lieConj.toLieHom.comp (piLieAction ξ)

theorem finiteVectorsPiLpLie_apply (X : L) (x : V) (i : ι) :
    (finiteVectorsPiLpLie hρ ξ X x).val i = (ξ i X (finiteVectorsPiLpEquiv hρ x i)).val :=
  rfl

/-- The coordinate projections intertwine the induced actions of the enveloping algebra. -/
theorem finiteVectorsPiLpLift_apply (z : UniversalEnvelopingAlgebra ℂ L) (x : V) (i : ι) :
    finiteVectorsPiLpEquiv hρ (UniversalEnvelopingAlgebra.lift ℂ (finiteVectorsPiLpLie hρ ξ) z x) i =
      UniversalEnvelopingAlgebra.lift ℂ (ξ i) z (finiteVectorsPiLpEquiv hρ x i) := by
  let e := (LinearMap.proj i).comp (finiteVectorsPiLpEquiv hρ).toLinearMap
  change e (UniversalEnvelopingAlgebra.lift ℂ (finiteVectorsPiLpLie hρ ξ) z x) =
    UniversalEnvelopingAlgebra.lift ℂ (ξ i) z (e x)
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℂ L t = z :=
    RingCon.mkₐ_surjective (α := ℂ) _ z
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap a =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | «ι» X =>
    change e (UniversalEnvelopingAlgebra.lift ℂ (finiteVectorsPiLpLie hρ ξ)
      (UniversalEnvelopingAlgebra.ι ℂ X) x) =
      UniversalEnvelopingAlgebra.lift ℂ (ξ i) (UniversalEnvelopingAlgebra.ι ℂ X) (e x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply, ha, hb]

/-- The transported Lie action is compatible with the group action when the coordinate
actions satisfy the Harish-Chandra module axioms. -/
theorem isGKModule_finiteVectorsPiLpLie [TopologicalSpace K] {P : HarishChandraPair K L}
    (hξ : ∀ i, P.IsGKModule (FiniteVectors.representation (τ i)) (ξ i)) :
    P.IsGKModule (FiniteVectors.representation ρ) (finiteVectorsPiLpLie hρ ξ) :=
  isGKModule_of_equiv (finiteVectorsPiLpEquiv hρ) (finiteVectorsPiLpEquiv_intertwines hρ)
    (HarishChandraPair.IsGKModule.pi P hξ)

end Lie

include hρ in
/-- A coordinatewise action is admissible if each coordinate action is admissible. -/
theorem isAdmissibleGKModule_piLp [TopologicalSpace K]
    (hτ : ∀ i, IsAdmissibleGKModule (τ i)) : IsAdmissibleGKModule ρ := by
  intro d σ hσ
  have : ∀ i, FiniteDimensional ℂ (gkIntertwiners (τ i) d σ) := fun i => hτ i d σ hσ
  let p (i : ι) : PiLp 2 E →ₗ[ℂ] E i :=
    (LinearMap.proj i).comp (WithLp.linearEquiv 2 ℂ (∀ i, E i)).toLinearMap
  let F : gkIntertwiners ρ d σ →ₗ[ℂ] (∀ i, gkIntertwiners (τ i) d σ) :=
    { toFun := fun T i => ⟨(p i).comp T.val, fun k v => by
        change T.val (σ k *ᵥ v) i = τ i k (T.val v i)
        rw [T.property k v, hρ]⟩
      map_add' := fun T S => funext fun i => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c T => funext fun i => Subtype.ext (LinearMap.comp_smul _ _ _) }
  refine Module.Finite.of_injective F fun T S h => Subtype.ext (LinearMap.ext fun x => ?_)
  exact PiLp.ext fun i => congrArg (fun A : gkIntertwiners (τ i) d σ => A.val x) (congrFun h i)

end Langlands.Shimura.KottwitzReal
