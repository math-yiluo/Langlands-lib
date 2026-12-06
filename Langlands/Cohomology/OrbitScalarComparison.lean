import Langlands.Cohomology.OrbitEvaluation
import Langlands.Representation.Homological.GroupCohomologyScalarNaturality
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Scalar comparison for the cohomology of sections over finitely many orbits -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option quotPrecheck false

namespace Langlands.Cohomology

open CategoryTheory groupCohomology MulAction
open scoped TensorProduct

namespace OrbitLinearTransport

variable {K L G S : Type} [Field K] [Field L] [Algebra K L] [Group G] [MulAction G S]
variable (L S) (A : Rep K G)

local notation "B" => (repExtendScalars K L G).obj A
local notation "tK" => constant (S := S) A.ρ
local notation "tL" => constant (S := S) (B).ρ
local notation "R" => repRestrictScalars K L

/-- The unit of scalar extension applied pointwise to sections. -/
def sectionsScalarUnit : (tK).sections ⟶ (R G).obj (tL).sections :=
  Rep.ofHom ⟨{
    toFun := fun f => (RestrictScalars.addEquiv K L (tL).sections).symm (fun s => 1 ⊗ₜ[K] f s)
    map_add' f g := by
      rw [← map_add]
      exact congrArg (RestrictScalars.addEquiv K L (tL).sections).symm
        (funext fun s => TensorProduct.tmul_add _ _ _)
    map_smul' r f := by
      rw [← RestrictScalars.addEquiv_symm_map_algebraMap_smul]
      apply congrArg (RestrictScalars.addEquiv K L (tL).sections).symm
      funext s
      change (1 : L) ⊗ₜ[K] (r • f s) = algebraMap K L r • ((1 : L) ⊗ₜ[K] f s)
      rw [TensorProduct.tmul_smul, ← algebraMap_smul L r ((1 : L) ⊗ₜ[K] f s)]
    }, fun _ => rfl⟩

/-- Scalar comparison for section cohomology, induced by the pointwise unit. -/
def sectionsScalarComparison (q : ℕ) :
    L ⊗[K] groupCohomology (tK).sections q →ₗ[L] groupCohomology (tL).sections q :=
  groupCohomologyScalarComparison (sectionsScalarUnit L S A) q

private theorem scalarComparison_cohomologyEval (s : S) (q : ℕ) :
    ((tL).cohomologyEval s q).hom ∘ₗ sectionsScalarComparison L S A q =
      groupCohomologyScalarComparison
        ((repExtendScalarsUnit K L (stabilizer G s)).app ((tK).fiber s)) q ∘ₗ
      ((tK).cohomologyEval s q).hom.baseChange L := by
  let f := sectionsScalarUnit L S A
  let f' := (repExtendScalarsUnit K L (stabilizer G s)).app ((tK).fiber s)
  have h : (Rep.resFunctor (stabilizer G s).subtype).map f ≫
        (R (stabilizer G s)).map ((tL).eval s) = (tK).eval s ≫ f' := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply (RestrictScalars.addEquiv K L ((tL).fiber s)).injective
    change ((tL).eval s).hom (fun y => (1 : L) ⊗ₜ[K] x y) = (1 : L) ⊗ₜ[K] ((tK).eval s).hom x
    rw [(tL).eval_apply s (fun y => (1 : L) ⊗ₜ[K] x y), (tK).eval_apply s x]
  exact groupCohomologyScalarComparison_map _ f f' ((tK).eval s) ((tL).eval s) h q

variable {J : Type} [Finite J] (a : J → S)

/-- If cohomology commutes with scalar extension at each stabilizer, it commutes
with the pointwise scalar comparison on sections over the whole set. -/
theorem sectionsScalarComparison_bijective
    (hcover : ∀ s, ∃ (j : J) (g : G), g • a j = s)
    (hsep : ∀ i j (g : G), g • a i = a j → i = j) (q : ℕ)
    (hf : ∀ j, Function.Bijective (groupCohomologyScalarComparison
      ((repExtendScalarsUnit K L (stabilizer G (a j))).app ((tK).fiber (a j))) q)) :
    Function.Bijective (sectionsScalarComparison L S A q) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let E := LinearEquiv.ofBijective
    (LinearMap.pi fun j => ((tK).cohomologyEval (a j) q).hom)
    ((tK).cohomologyEval_pi_bijective a hcover hsep q)
  let e := E.baseChange K L _ _ ≪≫ₗ TensorProduct.piRight K L L
    (fun j => groupCohomology ((tK).fiber (a j)) q)
  let C := LinearMap.pi fun j =>
    groupCohomologyScalarComparison
      ((repExtendScalarsUnit K L (stabilizer G (a j))).app ((tK).fiber (a j))) q ∘ₗ
      LinearMap.proj j
  have hC : Function.Bijective C := Function.Bijective.piMap hf
  let D := LinearMap.pi fun j => ((tL).cohomologyEval (a j) q).hom
  have hD : Function.Bijective D := (tL).cohomologyEval_pi_bijective a hcover hsep q
  have hEq : D ∘ₗ sectionsScalarComparison L S A q = C ∘ₗ e.toLinearMap := by
    apply LinearMap.ext
    intro z
    refine TensorProduct.inductionOn z ?_
      (fun _ _ hx hy => by simp only [map_add, hx, hy])
    intro l x
    funext j
    exact LinearMap.congr_fun (scalarComparison_cohomologyEval L S A (a j) q) (l ⊗ₜ[K] x)
  have h := hC.comp e.bijective
  change Function.Bijective (C ∘ₗ e.toLinearMap) at h
  rw [← hEq] at h
  exact ⟨fun _ _ he => h.injective (congrArg D he), fun y => by
    obtain ⟨x, hx⟩ := h.surjective (D y)
    exact ⟨x, hD.injective hx⟩⟩

/-- Finite-dimensional stabilizer cohomology implies finite-dimensional
cohomology of the section representation. -/
theorem finite_sectionsCohomology
    (hcover : ∀ s, ∃ (j : J) (g : G), g • a j = s)
    (hsep : ∀ i j (g : G), g • a i = a j → i = j) (q : ℕ)
    [∀ j, Module.Finite K (groupCohomology ((tK).fiber (a j)) q)] :
    Module.Finite K (groupCohomology (tK).sections q) := by
  let : Fintype J := Fintype.ofFinite J
  exact Module.Finite.of_injective
    (LinearMap.pi fun j => ((tK).cohomologyEval (a j) q).hom)
    ((tK).cohomologyEval_pi_bijective a hcover hsep q).injective

end OrbitLinearTransport

end Langlands.Cohomology
