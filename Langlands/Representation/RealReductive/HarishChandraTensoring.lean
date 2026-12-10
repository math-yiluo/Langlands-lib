import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.TensoringFunctor
import Langlands.Representation.Archimedean.AdmissibleTensorCovariants
import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.RelativeCohomologyFiniteVectors
import Langlands.Representation.Archimedean.RelativeCohomologyTensorIntertwiners
import Langlands.Representation.CompactFiniteTensorRepresentation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Harish-Chandra module structure on tensor products and their central eigenspaces -/

noncomputable section

open scoped TensorProduct
open Langlands.Archimedean
open Langlands.Representation (HasContinuousFiniteOrbits)

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

section Tensor

variable {K L X F : Type*} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]
  {P : HarishChandraPair K L}
  {ρX : Representation ℂ K X} {dX : L →ₗ⁅ℂ⁆ Module.End ℂ X}
  {ρF : Representation ℂ K F} {dF : L →ₗ⁅ℂ⁆ Module.End ℂ F}

private theorem hasDerivAt_tensorKRepresentation_tmul
    (hX : P.IsGKModule ρX dX) (hF : P.IsGKModule ρF dF)
    {γ : ℝ → K} {Y : L} (hγ : P.IsTangent γ Y) (hγ₀ : γ 0 = 1)
    (x : X) (f : F) (ℓ : (X ⊗[ℂ] F) →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (tensorKRepresentation ρX ρF (γ t) (x ⊗ₜ[ℂ] f)))
      (ℓ (tensorLieAction dX dF Y (x ⊗ₜ[ℂ] f))) 0 := by
  obtain ⟨n, u, a, hu⟩ := Langlands.Representation.exists_orbit_expansion x (hX.1 x)
  let B := TensorProduct.curry ℓ
  have hB (k : K) (y : F) :
      B (ρX k x) y = ∑ i, a i (ρX k x) * B (u i) y := by
    conv_lhs => rw [hu k]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs : HasDerivAt (fun t : ℝ =>
      ∑ i, a i (ρX (γ t) x) * B (u i) (ρF (γ t) f))
      (∑ i, (a i (dX Y x) * B (u i) f + a i (ρX 1 x) * B (u i) (dF Y f))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (hX.2.2.1 γ Y hγ x (a i)).fun_mul (hF.2.2.1 γ Y hγ f (B (u i)))
    simpa only [hγ₀, map_one, Module.End.one_apply] using h
  have hsX : HasDerivAt (fun t : ℝ => ∑ i, a i (ρX (γ t) x) * B (u i) f)
      (∑ i, a i (dX Y x) * B (u i) f) 0 :=
    HasDerivAt.fun_sum fun i _ => (hX.2.2.1 γ Y hγ x (a i)).mul_const (B (u i) f)
  have heX : (∑ i, a i (dX Y x) * B (u i) f) = B (dX Y x) f :=
    (hsX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hB (γ t) f)).unique
      (hX.2.2.1 γ Y hγ x (B.flip f))
  rw [Finset.sum_add_distrib, heX, ← hB 1 (dF Y f), map_one, Module.End.one_apply] at hs
  rw [tensorLieAction_tmul, map_add]
  refine hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change ℓ (tensorKRepresentation ρX ρF (γ t) (x ⊗ₜ[ℂ] f)) = _
  rw [tensorKRepresentation_tmul]
  exact hB (γ t) (ρF (γ t) f)

/-- The diagonal compact action and the tensor Lie action form a Harish-Chandra
module when both factors do. -/
theorem isGKModule_tensor (hP : P.IsCompatible)
    (hX : P.IsGKModule ρX dX) (hF : P.IsGKModule ρF dF) :
    P.IsGKModule (tensorKRepresentation ρX ρF) (tensorLieAction dX dF) := by
  have hcont := HasContinuousFiniteOrbits.tprod (ρ := ρX) (σ := ρF)
    ⟨hX.1, hX.2.1⟩ ⟨hF.1, hF.2.1⟩
  refine ⟨hcont.1, hcont.2, ?_, ?_⟩
  · intro γ Y hγ z ℓ
    induction z using TensorProduct.inductionOn with
    | tmul x f => exact hasDerivAt_tensorKRepresentation_tmul hX hF hγ (hP.tangent_zero γ Y hγ) x f ℓ
    | add z z' hz hz' => simpa only [map_add] using hz.fun_add hz'
  · intro k Y z
    induction z using TensorProduct.inductionOn with
    | tmul x f =>
      simp only [tensorLieAction_tmul, tensorKRepresentation_tmul, map_add, hX.2.2.2, hF.2.2.2]
    | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Tensoring an admissible compact action with a finite-dimensional action with
continuous coefficients preserves admissibility. -/
theorem isAdmissibleGKModule_tensor [ContinuousInv K] [FiniteDimensional ℂ F]
    (hX : IsAdmissibleGKModule ρX)
    (hF : ∀ (f : F) (ℓ : Module.Dual ℂ F), Continuous fun k => ℓ (ρF k f)) :
    IsAdmissibleGKModule (tensorKRepresentation ρX ρF) := by
  intro n τ hτ
  let η := Langlands.KFiniteDual.matrixRep τ
  have hη : HasContinuousFiniteOrbits η := by
    refine ⟨?_, fun x ℓ => ?_⟩
    · intro x
      change FiniteDimensional ℂ (FiniteVectors.orbitSpan η x)
      infer_instance
    · exact ℓ.continuous_of_finiteDimensional.comp
        ((Langlands.KFiniteDual.continuous_matrixRep hτ).comp (continuous_id.prodMk continuous_const))
  have hdual : HasContinuousFiniteOrbits ρF.dual := by
    refine ⟨?_, continuous_dual_coefficients ρF hF⟩
    intro x
    change FiniteDimensional ℂ (FiniteVectors.orbitSpan ρF.dual x)
    infer_instance
  have : FiniteDimensional ℂ (Representation.IntertwiningMap (η.tprod ρF.dual) ρX) :=
    finiteDimensional_intertwiningMap_of_isAdmissible _ _ (hη.tprod hdual).2 hX
  have : FiniteDimensional ℂ (Representation.IntertwiningMap η (ρX.tprod ρF)) :=
    Module.Finite.equiv (Representation.intertwiningMapTensorRightEquiv η ρX ρF).symm
  let J : gkIntertwiners (tensorKRepresentation ρX ρF) n τ →ₗ[ℂ]
      Representation.IntertwiningMap η (ρX.tprod ρF) :=
    { toFun := fun T => ⟨T.val, fun k => LinearMap.ext (T.prop k)⟩
      map_add' := fun T U => Representation.IntertwiningMap.ext (rfl : _)
      map_smul' := fun c T => Representation.IntertwiningMap.ext (rfl : _) }
  exact FiniteDimensional.of_injective J fun T U h => Subtype.ext
    (congrArg Representation.IntertwiningMap.toLinearMap h)

end Tensor

section GeneralizedEigenspace

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ R.maximalCompact V} {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  (χ : R.envelopingCenter → ℂ)

private theorem map_mem_generalizedEigenspace (T : Module.End ℂ V)
    (hT : ∀ z : R.envelopingCenter, Commute (UniversalEnvelopingAlgebra.lift ℂ d z) T)
    {x : V} (hx : x ∈ generalizedEigenspace d χ) : T x ∈ generalizedEigenspace d χ := by
  simp only [generalizedEigenspace, Submodule.mem_iInf] at hx ⊢
  exact fun z => Module.End.mapsTo_maxGenEigenspace_of_comm (hT z) (χ z) (hx z)

private theorem lie_mem_generalizedEigenspace (Y : R.complexLieAlgebra)
    {x : V} (hx : x ∈ generalizedEigenspace d χ) : d Y x ∈ generalizedEigenspace d χ := by
  refine map_mem_generalizedEigenspace R χ (d Y) (fun z => ?_) hx
  rw [← UniversalEnvelopingAlgebra.lift_ι_apply]
  have hz : Commute (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)
      (UniversalEnvelopingAlgebra.ι ℂ Y) :=
    ((Subalgebra.mem_center_iff.mp z.property) _).symm
  exact hz.map (UniversalEnvelopingAlgebra.lift ℂ d)

private theorem k_mem_generalizedEigenspace (hR : R.IsInnerType) (hGK : R.IsGKModule ρ d)
    (k : R.maximalCompact) {x : V} (hx : x ∈ generalizedEigenspace d χ) :
    ρ k x ∈ generalizedEigenspace d χ := by
  refine map_mem_generalizedEigenspace R χ (ρ k) (fun z => ?_) hx
  have hz := innerTypeEnvelopingCenter A G R hR (k : G) z z.property
  show _ * _ = _ * _
  ext x
  have h := rep_lift_eq R hGK k z x
  rw [hz] at h
  exact h.symm

/-- The compact subrepresentation on a generalized central eigenspace. -/
def generalizedEigenspaceSubrepresentation (hR : R.IsInnerType) (hGK : R.IsGKModule ρ d) :
    Subrepresentation ρ :=
  ⟨generalizedEigenspace d χ, fun k _ hx => k_mem_generalizedEigenspace R χ hR hGK k hx⟩

/-- The complex Lie action on a generalized central eigenspace. -/
def generalizedEigenspaceLieAction :
    R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (generalizedEigenspace d χ) :=
  HarishChandraPair.restrictLieAction d _ fun Y _ hx => lie_mem_generalizedEigenspace R χ Y hx

variable (hR : R.IsInnerType) (hGK : R.IsGKModule ρ d)

private def generalizedEigenspaceInclusion :
    (generalizedEigenspaceSubrepresentation R χ hR hGK).toRepresentation.IntertwiningMap ρ :=
  (generalizedEigenspace d χ).subtype.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl

/-- In inner type, a generalized central eigenspace carries the restricted
Harish-Chandra module structure. -/
theorem isGKModule_generalizedEigenspace :
    R.IsGKModule (generalizedEigenspaceSubrepresentation R χ hR hGK).toRepresentation
      (generalizedEigenspaceLieAction R (d := d) χ) := by
  let j := generalizedEigenspaceInclusion R χ hR hGK
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact (FiniteVectors.isFiniteVector_map_iff j Subtype.val_injective x).mp (hGK.1 x)
  · intro x ℓ
    obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    rw [← hℓ']
    exact hGK.2.1 x ℓ'
  · intro γ Y hγ x ℓ
    obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    rw [← hℓ']
    exact hGK.2.2.1 γ Y hγ x ℓ'
  · intro k Y x
    exact Subtype.ext (hGK.2.2.2 k Y x)

/-- The generalized central eigenspace of an admissible Harish-Chandra module
is admissible under the restricted compact action. -/
theorem isAdmissibleGKModule_generalizedEigenspace (hadm : IsAdmissibleGKModule ρ) :
    IsAdmissibleGKModule (generalizedEigenspaceSubrepresentation R χ hR hGK).toRepresentation :=
  hadm.of_injective (generalizedEigenspaceInclusion R χ hR hGK) Subtype.val_injective

/-- The generalized central eigenspace of a tensor product realizes the tensoring
image by its inclusion into the tensor product. -/
theorem isTensoringImage_generalizedEigenspace (hinner : R.IsInnerType)
    {X F : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup F] [Module ℂ F]
    {ρX : Representation ℂ R.maximalCompact X} {ρF : Representation ℂ R.maximalCompact F}
    {dX : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ X}
    {dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F}
    (htensor : R.IsGKModule (tensorKRepresentation ρX ρF) (tensorLieAction dX dF)) :
    IsTensoringImage (generalizedEigenspaceSubrepresentation R χ hinner htensor).toRepresentation
      (generalizedEigenspaceLieAction R (d := tensorLieAction dX dF) χ) ρX dX ρF dF χ :=
  ⟨(generalizedEigenspace (tensorLieAction dX dF) χ).subtype, Subtype.val_injective,
    fun _ _ => rfl, fun _ _ => rfl, Submodule.range_subtype _⟩

end GeneralizedEigenspace

end Langlands.RealReductive
