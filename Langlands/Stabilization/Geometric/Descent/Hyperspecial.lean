import Langlands.Stabilization.Geometric.Descent.Weights
import Langlands.Global.FiniteCompletionIntegers
import Langlands.GroupScheme.IntegralModel.MaximalCompact
import Langlands.GroupScheme.IntegralModel.ReductiveModelFibre
import Langlands.GroupScheme.IntegralModel.CoefficientPoints

/-! # Hyperspecial subgroups and change of conjugator in centralizer descent -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G Q : GroupScheme (Spec (CommRingCat.of F))}

section Finite

local instance completionValuativeRel (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

local instance completionLocalField (v : FinitePlace F) :
    IsNonarchimedeanLocalField (FiniteCompletion F v) := FiniteCompletion.isNonarchimedeanLocalField v

/-- The subgroup is the image of the integral sections of a reductive model. -/
def IsHyperspecial (v : FinitePlace F) (K : Subgroup (FinitePlaceGroupPoints F G v)) : Prop :=
  ∃ M : IntegralModel 𝒪[FiniteCompletion F v] (FiniteCompletion F v)
    (baseChanged F (FiniteCompletion F v) G),
    IsReductive M.group ∧ M.coefficientIntegralPoints F (FiniteCompletion F v) = K

variable {v : FinitePlace F} {K : Subgroup (FinitePlaceGroupPoints F G v)}

theorem IsHyperspecial.maximalCompact [IsAffine G.X.left] (h : IsHyperspecial v K) :
    IsCompact (K : Set (FinitePlaceGroupPoints F G v)) ∧
      ∀ L : Subgroup (FinitePlaceGroupPoints F G v),
        IsCompact (L : Set (FinitePlaceGroupPoints F G v)) → K ≤ L → L = K := by
  obtain ⟨M, hM, rfl⟩ := h
  have hG := isConnectedReductive_of_isReductive_model M hM
  have hc := IntegralModel.maximalCompactStatement _ _ hG M
    (hM.isConnectedReductive_algebraMap 𝓀[FiniteCompletion F v])
  exact ⟨(M.isCompact_coefficientIntegralPoints_iff F (FiniteCompletion F v)).mpr hc.1,
    M.coefficientIntegralPoints_maximal F (FiniteCompletion F v) hc.2⟩

end Finite

/-- The finite places outside `S` carry hyperspecial subgroups. -/
def HyperspecialOutside (S : Finset (Place F)) (K : Levels G) : Prop :=
  ∀ v : FinitePlace F, Sum.inr v ∉ S → IsHyperspecial v (K (.inr v))

/-- Changing the conjugator by a left compact factor and a right descendant
factor conjugates the resulting intersection by the latter factor. -/
theorem descendantLevels_change (hQ : IsConnectedReductive Q) (x : rationalPoints Q) (q : G ⟶ Q)
    (K : Levels G) (g g' : AdelicGroupPoints F G) (v : Place F)
    (k : PlaceGroupPoints F G v) (hk : k ∈ K v)
    (a : PlaceGroupPoints F (descendant hQ x q) v)
    (h : atPlace F G v g' = k * atPlace F G v g *
      (descendant hQ x q).affinePointsTarget (descendantι hQ x q) (placeCompletion F v) a) :
    ∀ u, u ∈ descendantLevels hQ x q K g' v ↔ a * u * a⁻¹ ∈ descendantLevels hQ x q K g v := by
  intro u
  rw [mem_descendantLevels, mem_descendantLevels, h, map_mul, map_mul, map_inv]
  let j := (descendant hQ x q).affinePointsTarget (descendantι hQ x q) (placeCompletion F v)
  let b := atPlace F G v g
  have he : k * b * j a * j u * (k * b * j a)⁻¹ = k * (b * (j a * j u * (j a)⁻¹) * b⁻¹) * k⁻¹ := by
    group
  rw [he, (K v).mul_mem_cancel_right ((K v).inv_mem hk), (K v).mul_mem_cancel_left hk]

end Langlands.Stabilization.Geometric.Descent
