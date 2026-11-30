import Langlands.BaseChange.ParabolicOrbitCompactAutomorphism
import Langlands.Representation.Geometric.ProductLeviSupportKernel

/-! # Entrywise covariance of the restriction to a product Levi -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q : BlockRefinement B)

local notation "E" => D.Carrier
local notation "P" => T.normalizedParabolicInductionFunctor (B.flatten Q)

/-- Restriction from the ambient induction to the coarse Levi carries
pointwise entrywise covariance to the normalized inner induction. -/
theorem productLeviRestrictionMap_eval_entrywise :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (A A' : SmoothRep.{0, v, z} ℂ ((B.flatten Q).Levi E))
      (a : A.representation.IntertwiningMap
        (A'.representation.comp (leviAut σ (B.flatten Q)).toMonoidHom))
      (f : (P).obj A) (f' : (P).obj A'),
      (∀ g : GeneralLinear n E, eval _ _ f' (entrywiseAut σ n g) = a (eval _ _ f g)) →
      ∀ m : B.Levi E,
        eval _ _ (productLeviRestrictionMap T B Q A' f') (leviAut σ B m) =
          a (eval _ _ (productLeviRestrictionMap T B Q A f) m) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ A A' a f f' hf m
  have hleft := flattenedInductionInStagesIso_hom_eval.{v, z} T B Q A' f' 1 (leviAut σ B m)
  have hright := flattenedInductionInStagesIso_hom_eval.{v, z} T B Q A f 1 m
  rw [mul_one, T.leviHalfModulus_entrywise B σ, ← entrywiseAut_leviEmbedding, hf] at hleft
  rw [mul_one] at hright
  refine hleft.trans (Eq.trans ?_ (congrArg (fun x => a x) hright).symm)
  exact (map_smul a.toLinearMap (T.leviHalfModulus B m : ℂ)⁻¹
    (eval _ _ f (B.leviEmbedding E m))).symm

end Langlands.PadicField.TopologicalData
