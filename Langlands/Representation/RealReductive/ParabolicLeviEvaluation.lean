import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ParabolicLeviAlgebra

/-! # Evaluation and the specialized Levi enveloping algebra -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCentralRadical
open Langlands.Archimedean

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private abbrev leviComplex := ℂ ⊗[ℝ] P.leviLieSubalgebra

/-- The shift used on the split factor when evaluating the normalized induction. -/
def leviEvaluationShift (ν : P.ComplexDual) : leviComplex P →ₗ[ℂ] ℂ :=
  let exponent : P.splitPart →ₗ[ℝ] ℂ := ν
  ComplexLieExtension.linear
    ((exponent + Complex.ofRealAm.toLinearMap.comp P.rho).comp P.leviSplitProjection)

theorem leviEvaluationShift_tmul (ν : P.ComplexDual) (c : ℂ) (X : P.leviLieSubalgebra) :
    P.leviEvaluationShift ν (c ⊗ₜ[ℝ] X) =
      c • (ν (P.leviSplitProjection X) + (P.rho (P.leviSplitProjection X) : ℂ)) :=
  rfl

theorem leviEvaluationShift_lie (ν : P.ComplexDual) (X Y : leviComplex P) :
    P.leviEvaluationShift ν ⁅X, Y⁆ = 0 := by
  induction X using TensorProduct.inductionOn with
  | add X X' hX hX' => simp [add_lie, hX, hX']
  | tmul z X =>
    induction Y using TensorProduct.inductionOn with
    | add Y Y' hY hY' => rw [LieRing.lie_add, map_add, hY, hY', add_zero]
    | tmul w Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, P.leviEvaluationShift_tmul,
        P.leviSplitProjection_lie]
      simp

/-- Specialization of the split factor of the Levi at `ν + ρ_P`. -/
def leviEvaluationProjection (hz : ZeroLeviLieAlgebraStatement.{u, v}) (ν : P.ComplexDual) :
    UniversalEnvelopingAlgebra ℂ (leviComplex P) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra :=
  (LieEnvelopingEquiv.map (baseChangeHom (K := ℂ) (P.leviZeroProjection hz))).comp
    (scalarShift (P.leviEvaluationShift ν) (P.leviEvaluationShift_lie ν))

theorem leviEvaluationProjection_ι (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (ν : P.ComplexDual) (X : leviComplex P) :
    P.leviEvaluationProjection hz ν (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (baseChangeHom (K := ℂ) (P.leviZeroProjection hz) X) +
        algebraMap ℂ _ (P.leviEvaluationShift ν X) := by
  rw [leviEvaluationProjection, AlgHom.comp_apply, scalarShift_ι, map_add,
    LieEnvelopingEquiv.map_generator, AlgHom.commutes]

theorem leviEvaluationProjection_surjective (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (ν : P.ComplexDual) : Function.Surjective (P.leviEvaluationProjection hz ν) := by
  let j := LieEnvelopingEquiv.map (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz))
  suffices (P.leviEvaluationProjection hz ν).comp j = AlgHom.id ℂ _ by
    intro x
    exact ⟨j x, DFunLike.congr_fun this x⟩
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change P.leviEvaluationProjection hz ν (j (UniversalEnvelopingAlgebra.ι ℂ X)) =
    UniversalEnvelopingAlgebra.ι ℂ X
  rw [show j (UniversalEnvelopingAlgebra.ι ℂ X) =
    UniversalEnvelopingAlgebra.ι ℂ (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) X) from
      LieEnvelopingEquiv.map_generator _ _, P.leviEvaluationProjection_ι]
  have hproj (Y : P.zeroLevi.complexLieAlgebra) :
      baseChangeHom (K := ℂ) (P.leviZeroProjection hz)
        (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) Y) = Y := by
    induction Y using TensorProduct.inductionOn with
    | add X Y hX hY => simp [hX, hY]
    | tmul z X => simp [P.leviZeroProjection_zeroLevi hz]
  have hshift (Y : P.zeroLevi.complexLieAlgebra) :
      P.leviEvaluationShift ν (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) Y) = 0 := by
    induction Y using TensorProduct.inductionOn with
    | add X Y hX hY => simp [hX, hY]
    | tmul z X => simp [P.leviEvaluationShift_tmul, P.leviSplitProjection_zeroLevi hz]
  rw [hproj, hshift, map_zero, add_zero]

theorem leviEvaluationProjection_mem_center (hz : ZeroLeviLieAlgebraStatement.{u, v})
    (ν : P.ComplexDual) {z : UniversalEnvelopingAlgebra ℂ (leviComplex P)}
    (hz' : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (leviComplex P))) :
    P.leviEvaluationProjection hz ν z ∈ P.zeroLevi.envelopingCenter :=
  Subalgebra.map_center_le_center (P.leviEvaluationProjection_surjective hz ν) ⟨z, hz', rfl⟩

section Intertwining

private abbrev inducedFrechet (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) := (P.normalizedInduction σ ν).toFrechet

private abbrev inducedSpace (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) := harishChandraSpace R (inducedFrechet P σ ν)

private abbrev inducingSpace (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :=
  harishChandraSpace P.zeroLevi σ.toFrechet

variable {P} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  (hz : ZeroLeviLieAlgebraStatement.{u, v})
  (represent : inducedSpace P σ ν →ₗ[ℂ] P.normalizedInductionSmooth σ ν)
  (hK : ∀ (k : R.maximalCompact) (a : inducedSpace P σ ν),
    represent (harishChandraKAction R (inducedFrechet P σ ν) k a) =
      P.normalizedInductionTranslation σ ν (k : G) (represent a))
  (hD : ∀ (X : R.lieAlgebra) (a : inducedSpace P σ ν) (g : G),
    HasDerivAt (fun t : ℝ => (represent a).val ((R.exp (t • X))⁻¹ * g))
      ((represent (harishChandraLieOperator R (inducedFrechet P σ ν) X a)).val g) 0)
  {ρσ : Representation ℂ P.zeroLevi.maximalCompact (inducingSpace P σ)}
  {dσ : P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (inducingSpace P σ)}
  (hσ : IsHarishChandraModuleOf P.zeroLevi σ.toFrechet ρσ dσ)

private abbrev specializedLieAction :=
  (((UniversalEnvelopingAlgebra.lift ℂ dσ).comp (P.leviEvaluationProjection hz ν) :
    UniversalEnvelopingAlgebra ℂ (leviComplex P) →ₐ[ℂ] Module.End ℂ (inducingSpace P σ)) :
      UniversalEnvelopingAlgebra ℂ (leviComplex P) →ₗ⁅ℂ⁆ Module.End ℂ (inducingSpace P σ)).comp
        (UniversalEnvelopingAlgebra.ι ℂ)

set_option maxHeartbeats 800000 in
include hσ in
private theorem inducedEvaluation_levi (X : leviComplex P) (a : inducedSpace P σ ν) :
    inducedEvaluation represent hK hD hz
        (harishChandraLieAction R (inducedFrechet P σ ν) (P.complexLeviInclusion X) a) =
      specializedLieAction hz (ν := ν) (dσ := dσ) X (inducedEvaluation represent hK hD hz a) := by
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY =>
    simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul c X =>
    have hzero := P.inducedEvaluation_lie_tmul represent hK hD hz hσ
      (P.leviZeroProjection hz X) a
    have hsplit := inducedEvaluationRaw_split represent hD (P.leviSplitProjection X) a
    have hsplitAction (x y : R.lieAlgebra) :
        harishChandraLieOperator R (inducedFrechet P σ ν) (x + y) =
          harishChandraLieOperator R (inducedFrechet P σ ν) x +
            harishChandraLieOperator R (inducedFrechet P σ ν) y :=
      map_add (harishChandraRealDerivative R (inducedFrechet P σ ν)) x y
    apply Subtype.ext
    change (inducedEvaluationRaw represent)
        (harishChandraLieAction R (inducedFrechet P σ ν)
          (baseChangeHom (K := ℂ) P.leviInclusion (c ⊗ₜ[ℝ] X)) a) = _
    have hinc : P.leviInclusion X = P.splitLieMap (P.leviSplitProjection X) +
        P.zeroLeviLieMap hz (P.leviZeroProjection hz X) :=
      P.leviInclusion_eq_split_add_zero hz X
    rw [baseChangeHom_tmul, harishChandraLieAction_tmul, hinc, hsplitAction]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, hsplit]
    change _ = (((UniversalEnvelopingAlgebra.lift ℂ dσ)
      (P.leviEvaluationProjection hz ν (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))))
        (inducedEvaluation represent hK hD hz a) : σ.toFrechet.Space)
    rw [P.leviEvaluationProjection_ι, baseChangeHom_tmul, map_add,
      UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes]
    have hd (Y : P.zeroLevi.lieAlgebra) : dσ (c ⊗ₜ[ℝ] Y) = c • dσ (1 ⊗ₜ[ℝ] Y) := by
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hd]
    simp only [LinearMap.add_apply, Module.algebraMap_end_apply, P.leviEvaluationShift_tmul,
      LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, ← hzero]
    change _ = c • inducedEvaluationRaw represent
        (harishChandraLieOperator R (inducedFrechet P σ ν)
          (P.zeroLeviLieMap hz (P.leviZeroProjection hz X)) a) +
      (c • (ν (P.leviSplitProjection X) + (P.rho (P.leviSplitProjection X) : ℂ))) •
        inducedEvaluationRaw represent a
    rw [smul_add, smul_smul, smul_eq_mul, add_comm]

include hσ in
/-- Evaluation at one intertwines the Levi enveloping action with the
inducing action after specialization of the split factor. -/
theorem inducedEvaluation_enveloping_levi
    (z : UniversalEnvelopingAlgebra ℂ (leviComplex P)) (a : inducedSpace P σ ν) :
    inducedEvaluation represent hK hD hz
      (UniversalEnvelopingAlgebra.lift ℂ (harishChandraLieAction R (inducedFrechet P σ ν))
        (LieEnvelopingEquiv.map P.complexLeviInclusion z) a) =
      UniversalEnvelopingAlgebra.lift ℂ dσ (P.leviEvaluationProjection hz ν z)
        (inducedEvaluation represent hK hD hz a) := by
  let d := harishChandraLieAction R (inducedFrechet P σ ν)
  have h₁ : UniversalEnvelopingAlgebra.lift ℂ (d.comp P.complexLeviInclusion) =
      (UniversalEnvelopingAlgebra.lift ℂ d).comp (LieEnvelopingEquiv.map P.complexLeviInclusion) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (d.comp P.complexLeviInclusion)
        (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.lift ℂ d
        (LieEnvelopingEquiv.map P.complexLeviInclusion (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have h₂ : UniversalEnvelopingAlgebra.lift ℂ (specializedLieAction hz (ν := ν) (dσ := dσ)) =
      (UniversalEnvelopingAlgebra.lift ℂ dσ).comp (P.leviEvaluationProjection hz ν) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change UniversalEnvelopingAlgebra.lift ℂ (specializedLieAction hz (ν := ν) (dσ := dσ))
        (UniversalEnvelopingAlgebra.ι ℂ X) = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  have h := envelopingAction_intertwine (d.comp P.complexLeviInclusion)
    (specializedLieAction hz (ν := ν) (dσ := dσ)) (inducedEvaluation represent hK hD hz)
    (inducedEvaluation_levi hz represent hK hD hσ) z a
  change inducedEvaluation represent hK hD hz
      (UniversalEnvelopingAlgebra.lift ℂ (d.comp P.complexLeviInclusion) z a) =
    UniversalEnvelopingAlgebra.lift ℂ (specializedLieAction hz (ν := ν) (dσ := dσ)) z
      (inducedEvaluation represent hK hD hz a) at h
  simpa only [h₁, h₂, AlgHom.comp_apply] using h

end Intertwining

end Langlands.RealReductive.ParabolicPair
