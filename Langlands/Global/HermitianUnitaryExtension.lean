import Langlands.Global.HermitianFrameCoordinates
import Langlands.Global.HermitianFrameReflection

/-! # Extending Hermitian triple isometries to coefficient algebras -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Langlands.Shimura Module
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

section Pair
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "V" => (D × D × D)

/-- The Hermitian pairing as a bilinear map over the fixed scalar ring. -/
def framePairLinear : V →ₗ[R] V →ₗ[R] D where
  toFun x := {
    toFun := framePair σ a x
    map_add' := framePair_add_right σ a x
    map_smul' := by
      intro c y
      simp only [framePair, Prod.smul_fst, Prod.smul_snd, mul_smul_comm, ← smul_add]
      rfl }
  map_add' x y := LinearMap.ext fun z => framePair_add_left σ a x y z
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change framePair σ a (c • x) y = c • framePair σ a x y
    simp only [framePair, Prod.smul_fst, Prod.smul_snd, σ.apply_smul, smul_mul_assoc, ← smul_add]

/-- Testing on pairs of basis vectors detects preservation of the pairing. -/
theorem mem_frameUnitary_of_basis {ι : Type} (b : Basis ι R V) (g : V ≃ₗ[R] V)
    (h : ∀ i j, framePair σ a (g (b i)) (g (b j)) = framePair σ a (b i) (b j)) :
    g ∈ frameUnitary σ a := by
  let P := framePairLinear σ a
  have he : P.compl₁₂ g.toLinearMap g.toLinearMap = P := by
    apply b.ext
    intro i
    apply b.ext
    exact h i
  intro x y
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

/-- For an invertible line coefficient the pairing separates triples. -/
theorem eq_of_framePair_eq (ha : IsUnit a) {x y : V}
    (h : ∀ z, framePair σ a z x = framePair σ a z y) : x = y := by
  refine Prod.ext (ha.mul_left_cancel ?_) (Prod.ext ?_ ?_)
  · simpa [framePair] using h (1,0,0)
  · simpa [framePair] using h (0,0,1)
  · simpa [framePair] using h (0,1,0)

/-- Isometries automatically commute with the right algebra action. -/
theorem frameUnitary_right (ha : IsUnit a) (g : frameUnitary σ a) (d : D) (x : V) :
    g.val (frameRight d x) = frameRight d (g.val x) := by
  apply eq_of_framePair_eq σ a ha
  intro z
  obtain ⟨y,rfl⟩ := g.val.surjective z
  rw [g.property, framePair_right_right, framePair_right_right, g.property]

end Pair

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
    (R : Type) [CommRing R] [Algebra ℚ R]
local notation "V" => (B × B × B)
local notation "D" => (R ⊗[ℚ] B)
local notation "W" => (D × D × D)

/-- The linear automorphism of extended triples obtained by tensoring. -/
def extendFrameEquiv (g : V ≃ₗ[ℚ] V) : W ≃ₗ[R] W :=
  (frameTensorEquiv R).symm.trans ((g.baseChange ℚ R V V).trans (frameTensorEquiv R))

theorem extendFrameEquiv_extension (g : V ≃ₗ[ℚ] V) (x : V) :
    extendFrameEquiv R g (frameExtension R x) = frameExtension R (g x) := by
  change extendFrameEquiv R g (frameTensorEquiv R (1 ⊗ₜ[ℚ] x)) = _
  rw [extendFrameEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- Isometry group after extension of the coefficient ring. -/
abbrev extendedFrameUnitary := frameUnitary (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B))

variable [Module.Finite ℚ B]

/-- The canonical homomorphism extending isometries of rational triples. -/
def extendFrameUnitary : frameUnitary σ (a : B) →* extendedFrameUnitary σ a R where
  toFun g := ⟨extendFrameEquiv R g.val, by
    apply mem_frameUnitary_of_basis _ _ (extendedFrameBasis (finBasis ℚ V) R)
    intro i j
    rw [extendedFrameBasis_apply, extendedFrameBasis_apply, extendFrameEquiv_extension,
      extendFrameEquiv_extension, framePair_extension, framePair_extension, g.property]⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (extendedFrameBasis (finBasis ℚ V) R).ext
    intro i
    rw [extendedFrameBasis_apply]
    exact extendFrameEquiv_extension R 1 _
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (extendedFrameBasis (finBasis ℚ V) R).ext
    intro i
    rw [extendedFrameBasis_apply]
    change extendFrameEquiv R (g.val * h.val) (frameExtension R _) =
      extendFrameEquiv R g.val (extendFrameEquiv R h.val (frameExtension R _))
    rw [extendFrameEquiv_extension, extendFrameEquiv_extension, extendFrameEquiv_extension]
    rfl

theorem extendFrameUnitary_extension (g : frameUnitary σ (a : B)) (x : V) :
    (extendFrameUnitary σ a R g).val (frameExtension R x) = frameExtension R (g.val x) :=
  extendFrameEquiv_extension R g.val x

/-- The diagonal homomorphism into the real and finite isometry groups. -/
def frameUnitaryDiagonal := (extendFrameUnitary σ a ℝ).prod (extendFrameUnitary σ a (FiniteAdeles ℚ))

theorem frameUnitaryDiagonal_injective : Function.Injective (frameUnitaryDiagonal σ a) := by
  intro g h he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply frameDiagonal_injective
  apply Prod.ext
  · change frameExtension ℝ (g.val x) = frameExtension ℝ (h.val x)
    rw [← extendFrameUnitary_extension σ a ℝ g, ← extendFrameUnitary_extension σ a ℝ h]
    exact congrArg (fun z => z.1.val (frameExtension ℝ x)) he
  · change frameExtension (FiniteAdeles ℚ) (g.val x) = frameExtension (FiniteAdeles ℚ) (h.val x)
    rw [← extendFrameUnitary_extension σ a _ g, ← extendFrameUnitary_extension σ a _ h]
    exact congrArg (fun z => z.2.val (frameExtension (FiniteAdeles ℚ) x)) he

end Langlands.Global.WeilSiegel
