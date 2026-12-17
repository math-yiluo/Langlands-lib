import Langlands.Endoscopy.GenericIntertwining.Equations
import Langlands.Representation.NormalizedIntertwining.UnnormalizedBridge
import Langlands.Representation.Plancherel.LeviInflatedNormalization

/-! # Block induction and the generic Weyl operator for GL

The block-permuted tensor product must be identified with the original
carrier before applying the same inducing functional to the target.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- The standard block parabolic, with the diagonal Levi as a matrix subgroup. -/
abbrev standard : Parabolic (GeneralLinear N F.Carrier) where
  P := B.parabolic F.Carrier
  M := B.leviSubgroup F.Carrier
  N := B.unipotentSubgroup F.Carrier
  split := B.generalSemidirectDecomposition
  closed := B.isClosed_unipotentSubgroup F.Carrier

/-- The pinned representative in the block model, including the Tits signs. -/
def weyl : Lift (standard F B) (standard F (permutedShape B σ)) where
  rep := weylRepresentative B σ
  carries := mem_leviSubgroup_iff_conj F B σ

variable (π : Blocks.{u, v} F.canonicalTopologicalData B) (s : Fin B.length → ℂ)

/-- The twisted block tensor action on the embedded Levi. -/
abbrev leviAction :
    Representation ℂ (standard F B).M (BlockTensor F.canonicalTopologicalData B π) :=
  (embeddedInducing F.canonicalTopologicalData B π s).representation

private def valueEquiv :
    (twist (F.canonicalTopologicalData.parabolicHalfModulus B)
      ((leviTensor F.canonicalTopologicalData B π s).representation.comp
        (B.leviProjection F.Carrier))).Equiv
      (Aubert.General.inducingRepresentation B.generalSemidirectDecomposition
        (B.isClosed_unipotentSubgroup F.Carrier) (embeddedInducing F.canonicalTopologicalData B π s)) :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g => by
    rw [Plancherel.inducingRepresentation_eq_leviInflated _ _ (sourceRadical_isUnimodular F B)]
    exact (leviTwistedInducingEquiv F.canonicalTopologicalData B π s).isIntertwining' g

/-- Comparison of the full parabolic half modulus and the block model. -/
def source : (induced F.canonicalTopologicalData B π s).representation.Equiv
    ((standard F B).ind (leviAction F B π s)) :=
  Induction.smoothInducedEquiv (B.parabolic F.Carrier) (valueEquiv F B π s)

private theorem valueEquiv_apply (x : BlockTensor F.canonicalTopologicalData B π) :
    valueEquiv F B π s x = x := rfl

@[simp] theorem source_eval (f : induced F.canonicalTopologicalData B π s)
    (g : GeneralLinear N F.Carrier) :
    (standard F B).eval (leviAction F B π s) (source F B π s f) g = inducedEval f g := by
  exact (Induction.smoothInducedEquiv_eval (B.parabolic F.Carrier) (valueEquiv F B π s) f g).trans
    (valueEquiv_apply F B π s (inducedEval f g))

/-- The target tensor equivalence for the same lift as in `weyl`. -/
def reindex : ((weyl F B σ).act (leviAction F B π s)).Equiv
    (leviAction F (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s)) :=
  weylConjEmbeddedEquiv F B σ π s

/-- Put a block intertwiner on the two induced spaces of Theorem 1.8.1. -/
def operator (R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)) :
    ((standard F B).ind (leviAction F B π s)).IntertwiningMap
      ((standard F (permutedShape B σ)).ind ((weyl F B σ).act (leviAction F B π s))) :=
  ((standard F (permutedShape B σ)).map (reindex F B σ π s).symm).comp
    ((source F (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s)).toIntertwiningMap.comp
      (R.comp (source F B π s).symm.toIntertwiningMap))

theorem reindex_symm_apply
    (x : BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π)) :
    (reindex F B σ π s).symm.toLinearEquiv x =
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) σ).symm x := by
  let e := PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) σ
  apply e.injective
  exact (weylConjEmbeddedEquiv_apply F B σ π s
    ((reindex F B σ π s).symm.toLinearEquiv x)).symm.trans
      (((reindex F B σ π s).toLinearEquiv.apply_symm_apply x).trans
        (e.apply_symm_apply x).symm)

theorem operator_source
    (R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s))
    (f : induced F.canonicalTopologicalData B π s) :
    operator F B σ π s R (source F B π s f) =
      (standard F (permutedShape B σ)).map (reindex F B σ π s).symm
        (source F (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s) (R f)) := by
  change (standard F (permutedShape B σ)).map (reindex F B σ π s).symm
    (source F (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s)
      (R ((source F B π s).symm (source F B π s f)))) = _
  rw [Representation.Equiv.symm_apply_apply]

/-- Undoing the tensor permutation leaves the value in the original
inducing space, with no translation of the argument. -/
theorem operator_eval
    (R : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s))
    (f : induced F.canonicalTopologicalData B π s) (g : GeneralLinear N F.Carrier) :
    (standard F (permutedShape B σ)).eval ((weyl F B σ).act (leviAction F B π s))
      (operator F B σ π s R (source F B π s f)) g =
      (PiTensorProduct.reindex ℂ (fun i => (π i : Type v)) σ).symm (inducedEval (R f) g) := by
  rw [operator_source]
  refine ((standard F (permutedShape B σ)).map_eval (reindex F B σ π s).symm
    (source F (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s) (R f)) g).trans ?_
  rw [source_eval]
  exact reindex_symm_apply F B σ π s _

open MeasureTheory Plancherel

/-- The transported block integral on the original tensor space, evaluated
at `w g` as required by the quotient convention for `StandardIntertwining`. -/
theorem operator_integral [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)
    {J : InducedMap F.canonicalTopologicalData B π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hJ : IsIntertwiningIntegral μ σ π s J)
    (f : induced F.canonicalTopologicalData B π s) :
    letI : MeasurableSpace (StandardIntertwining.QuotientSpace
      (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := borel _
    StandardIntertwining.HasIntegral B.generalSemidirectDecomposition
      (B.isClosed_unipotentSubgroup F.Carrier) (targetRadical F B σ)
      (embeddedInducing F.canonicalTopologicalData B π s)
      (inversionMeasure F.canonicalTopologicalData B μ σ) (toLeviTwisted f)
      (fun g => (standard F (permutedShape B σ)).eval ((weyl F B σ).act (leviAction F B π s))
        (operator F B σ π s J (source F B π s f)) ((weyl F B σ).rep * g)) := by
  intro g
  dsimp only
  erw [operator_eval F B σ π s J f ((weyl F B σ).rep * g)]
  exact hJ f g

end Langlands.Endoscopy.GenericIntertwining.BlockModels
