import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.ComplexGroupHarishChandraComparisonStatement
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.KFiniteAnalytic
import Langlands.Representation.RealReductive.UnitaryAdmissibility

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory
open scoped Matrix TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace

universe w

private theorem admissible_and_irreducible_of_matrix_model {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (P : ComplexGroupRepresentation n) (V : HilbertRepresentation.{0, w} (ComplexGroup n))
    (U : V.Space ≃L[ℂ] P.Space)
    (hU : ∀ g x, U (V.action g x) = P.action g (U x)) :
    IsAdmissibleLC V.action R.maximalCompact ∧ IsTopologicallyIrreducibleLC V.action := by
  let P' : HilbertRepresentation (ComplexGroup n) :=
    { Space := P.Space, action := P.action, continuous_action := P.continuous_action }
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary P' P.irreducible P.unitary
  refine ⟨?_, ?_⟩
  · intro d τ hτ
    change FiniteDimensional ℂ (intertwiners V.action R.maximalCompact d τ)
    have := hadm d τ hτ
    let f : intertwiners V.action R.maximalCompact d τ →ₗ[ℂ]
        intertwiners P.action R.maximalCompact d τ :=
      { toFun := fun T => ⟨U.toLinearEquiv.toLinearMap.comp T.1, fun k x => by
          change U (T.1 (τ k *ᵥ x)) = P.action (k : ComplexGroup n) (U (T.1 x))
          rw [T.2 k x, hU]⟩
        map_add' := fun S T => Subtype.ext (LinearMap.comp_add _ _ _)
        map_smul' := fun c T => Subtype.ext (LinearMap.comp_smul _ _ _) }
    refine Module.Finite.of_injective f fun S T hST => ?_
    exact Subtype.ext (LinearMap.ext fun x => U.injective
      (LinearMap.congr_fun (congrArg Subtype.val hST) x))
  · refine ⟨U.toEquiv.nontrivial_congr.mpr P.irreducible.1, fun W hW hInv => ?_⟩
    let W' := W.comap U.symm.toLinearEquiv.toLinearMap
    have hW' : IsClosed (W' : Set P.Space) := hW.preimage U.symm.continuous
    have hInv' (g : ComplexGroup n) (y : P.Space) (hy : y ∈ W') : P.action g y ∈ W' := by
      change U.symm (P.action g y) ∈ W
      rw [show U.symm (P.action g y) = V.action g (U.symm y) by
        apply U.injective
        rw [U.apply_symm_apply, hU, U.apply_symm_apply]]
      exact hInv g _ hy
    have hcomap : W'.comap U.toLinearEquiv.toLinearMap = W := by
      ext x
      change U.symm (U x) ∈ W ↔ x ∈ W
      rw [U.symm_apply_apply]
    rcases P.irreducible.2 W' hW' hInv' with h | h
    · left
      rw [← hcomap, h, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr U.injective
    · right
      rw [← hcomap, h, Submodule.comap_top]

private theorem complex_maximalCompact_eq_unitary {n : ℕ}
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (hR : ∀ g, R.toUnits g = g) (hdag : ∀ a, R.dagger a = compactInvolution n a) :
    R.maximalCompact = (compactInvolution n).unitary := by
  ext g
  rw [R.mem_maximalCompact_iff_dagger_mul_self, hR, hdag, AlgebraInvolution.mem_unitary_iff]
  change ((↑((compactInvolution n).units g * g) : MatrixAlgebra n) = ↑(1 : ComplexGroup n)) ↔
    ((↑(g * (compactInvolution n).units g) : MatrixAlgebra n) = ↑(1 : ComplexGroup n))
  rw [← Units.ext_iff, ← Units.ext_iff, mul_eq_one_comm]

/-- Differentiating a Hilbert orbit along the real exponential gives its Harish-Chandra action. -/
theorem hasDerivAt_hilbert_exp {n : ℕ}
    {R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)}
    {V : HilbertRepresentation.{0, w} (ComplexGroup n)}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet)}
    {dρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)}
    (hHC : IsHarishChandraModuleOf R V.toFrechet ρ dρ) (X : R.lieAlgebra)
    (x : harishChandraSpace R V.toFrechet) :
    HasDerivAt (fun t : ℝ => V.action (R.exp (t • X)) (x : V.toFrechet.Space))
      (dρ ((1 : ℂ) ⊗ₜ[ℝ] X) x : V.toFrechet.Space) 0 := by
  let v : V.Space := x.val
  let y : V.Space := (dρ ((1 : ℂ) ⊗ₜ[ℝ] X) x).val
  change HasDerivAt (fun t : ℝ => V.action (R.exp (t • X)) v) y 0
  have h : Filter.Tendsto (fun t : ℝ => t⁻¹ • (V.action (R.exp (t • X)) v - v))
      (𝓝[≠] 0) (𝓝 y) := RealReductiveGroup.hasLieDerivativeFrechet_dπ hHC X x
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [zero_add, zero_smul, RealReductiveGroup.exp_zero, map_one,
    one_apply_eq_self] using h

/-- The equivalence of Hilbert representations restricts to the finite vectors and
intertwines their actions. -/
theorem complexGroupHarishChandraComparison : ComplexGroupHarishChandraComparisonStatement.{w} := by
  intro n R hR hdag eP heP hcurve P V U hU ρ dρ hHC
  have hK := complex_maximalCompact_eq_unitary R hR hdag
  obtain ⟨hadm, hirr⟩ := admissible_and_irreducible_of_matrix_model R P V U hU
  have hV : harishChandraSpace R V.toFrechet =
      kFiniteVectors (linearRepresentation V.action) R.maximalCompact :=
    harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm
  have hP : (complexFinite n P.action).toSubmodule =
      kFiniteVectors (linearRepresentation P.action) R.maximalCompact := by
    rw [hK]
    rfl
  have hUfinite (x : harishChandraSpace R V.toFrechet) :
      U (x : V.toFrechet.Space) ∈ (complexFinite n P.action).toSubmodule := by
    rw [hP]
    apply mem_kFiniteVectors_of_intertwining U.toLinearEquiv.toLinearMap hU
    rw [← hV]
    exact x.2
  have hUsymm (g : ComplexGroup n) (y : P.Space) :
      U.symm (P.action g y) = V.action g (U.symm y) := by
    apply U.injective
    rw [U.apply_symm_apply, hU, U.apply_symm_apply]
  have hUsymmFinite (y : (complexFinite n P.action).toSubmodule) :
      U.symm (y : P.Space) ∈ harishChandraSpace R V.toFrechet := by
    rw [hV]
    apply mem_kFiniteVectors_of_intertwining U.symm.toLinearEquiv.toLinearMap hUsymm
    rw [← hP]
    exact y.2
  let E : harishChandraSpace R V.toFrechet ≃ₗ[ℂ] (complexFinite n P.action).toSubmodule :=
    { toFun := fun x => ⟨U (x : V.toFrechet.Space), hUfinite x⟩
      invFun := fun y => ⟨U.symm (y : P.Space), hUsymmFinite y⟩
      left_inv := fun x => Subtype.ext (U.symm_apply_apply (x : V.toFrechet.Space))
      right_inv := fun y => Subtype.ext (U.apply_symm_apply (y : P.Space))
      map_add' := fun x y => Subtype.ext (U.map_add (x : V.toFrechet.Space) (y : V.toFrechet.Space))
      map_smul' := fun c x => Subtype.ext (U.map_smul c (x : V.toFrechet.Space)) }
  refine ⟨hK, hadm, hirr, E, fun _ => rfl, ?_, ?_⟩
  · intro k x
    change U (ρ k x : V.toFrechet.Space) =
      P.action (k : ComplexGroup n) (U (x : V.toFrechet.Space))
    exact (congrArg (fun y : V.toFrechet.Space => U y) (hHC.1 k x)).trans
      (hU (k : ComplexGroup n) x.val)
  · have hOne (X : R.lieAlgebra) (x : harishChandraSpace R V.toFrechet) :
        E (dρ ((1 : ℂ) ⊗ₜ[ℝ] X) x) = P.lie (eP ((1 : ℂ) ⊗ₜ[ℝ] X)) (E x) := by
      have hVderiv := hasDerivAt_hilbert_exp hHC X x
      have hPderiv := P.differentiates _ _ (hcurve X) (E x)
      let Ureal := U.toContinuousLinearMap.restrictScalars ℝ
      have hComp := Ureal.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hVderiv
      have hFun :
          Ureal ∘ (fun t : ℝ => V.action (R.exp (t • X)) (x : V.toFrechet.Space)) =
            fun t : ℝ => P.action (R.exp (t • X)) (E x : P.Space) :=
        funext fun t => hU (R.exp (t • X)) (x : V.toFrechet.Space)
      have hDeriv := hFun ▸ hComp
      rw [heP, one_smul]
      exact Subtype.ext (hDeriv.unique hPderiv)
    intro Z x
    refine TensorProduct.inductionOn
      (motive := fun Z : ℂ ⊗[ℝ] R.lieAlgebra => E (dρ Z x) = P.lie (eP Z) (E x))
      Z ?_ ?_
    · intro c X
      have h : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [h, map_smul, LinearMap.smul_apply, hOne]
    · intro Z₁ Z₂ ih₁ ih₂
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

end Langlands.RealReductive
