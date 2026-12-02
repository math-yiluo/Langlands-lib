import Langlands.Representation.Hecke.HyperspecialCornerCommutativityStatement
import Langlands.Representation.Hecke.GelfandTrick
import Langlands.Representation.Aubert.General.RationalPointSecondCountable
import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement
import Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement

/-!
# Commutativity of the hyperspecial Hecke algebra from a Cartan decomposition and a torus inversion

The theorem `Langlands.Hecke.hyperspecialCornerCommutativity_of_cartan_of_torusInversion` derives
`Langlands.Hecke.HyperspecialCornerCommutativityStatement` (Getz–Hahn, Theorem 5.5.2) by
Gelfand's argument. It uses the covering part of the Cartan decomposition
`G(F) = K · i(S(F)) · K` for every maximal split torus of the model
(`Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement`), and a continuous
automorphism of `G(F)` preserving `K` and inverting one such torus
(`Langlands.GroupScheme.IntegralModel.HyperspecialTorusInversionStatement`). The automorphism
then sends every `x` into `K x⁻¹ K` and preserves every Haar measure, which is the input of
`Langlands.Hecke.HeckeAlgebra.Corner.mul_comm_of_measurePreserving`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Hecke

/-- Gelfand's argument: the Cartan decomposition at `K = M.integralPoints` relative to every
maximal split torus of the model, together with a continuous automorphism of `G(F)` preserving
`K` and inverting one such torus, implies that the Hecke algebra of `K` is commutative. -/
theorem hyperspecialCornerCommutativity_of_cartan_of_torusInversion
    (hCartan : BruhatTits.Cartan.HyperspecialModelTorusCartanStatement.{u})
    (hInversion : GroupScheme.IntegralModel.HyperspecialTorusInversionStatement.{u}) :
    HyperspecialCornerCommutativityStatement.{u} := by
  intro F _ _ _ _ G hG M hM
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let : MeasurableSpace (rationalPoints G) := borel (rationalPoints G)
  have : BorelSpace (rationalPoints G) := ⟨rfl⟩
  intro K hK hKM ν _ f g
  obtain ⟨S, j, hS, hj, hres, hgen, θ, hθK, hθ⟩ := hInversion F G hG M hM
  have hKset : (K : Set (rationalPoints G)) = M.integralPoints := by
    rw [← hKM]; rfl
  have hθK' : θ ⁻¹' (K : Set (rationalPoints G)) = K := by
    rw [hKset]; exact hθK
  have hmemθ : ∀ k ∈ M.integralPoints, θ k ∈ M.integralPoints := fun k hk => by
    have : k ∈ θ ⁻¹' (M.integralPoints : Set (rationalPoints G)) := by rw [hθK]; exact hk
    exact this
  have : T2Space F := BruhatTits.localField_t2Space F
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) :=
    Aubert.General.RationalPointFamily.reductiveRationalPoint_secondCountable F G hG
  have : ν.Regular :=
    Measure.regular_of_isMulLeftInvariant hK
      ⟨1, (K.isOpen.interior_eq).symm ▸ K.one_mem⟩ hK.measure_lt_top.ne
  refine HeckeAlgebra.Corner.mul_comm_of_measurePreserving ν K hK θ
    (measurePreserving_of_preimage_eq ν K hK θ hθK') ?_ f g
  intro x
  obtain ⟨k₁, hk₁, k₂, hk₂, s, rfl⟩ :=
    hCartan F G hG M hM S hS j hj hres hgen x
  have hk₁' : θ k₁ * k₂ ∈ M.integralPoints := M.integralPoints.mul_mem (hmemθ k₁ hk₁) hk₂
  have hk₂' : k₁ * θ k₂ ∈ M.integralPoints := M.integralPoints.mul_mem hk₁ (hmemθ k₂ hk₂)
  rw [← hKM] at hk₁' hk₂'
  refine ⟨⟨_, hk₁'⟩, ⟨_, hk₂'⟩, ?_⟩
  simp only [map_mul, hθ, mul_inv_rev]
  group

end Langlands.Hecke
