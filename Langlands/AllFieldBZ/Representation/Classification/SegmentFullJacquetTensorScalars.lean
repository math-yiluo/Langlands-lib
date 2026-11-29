import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetScalars
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Smooth.Schur.Proof

/-! Central block-scalar actions on the actual reordered segment tensors. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

namespace Langlands.AllFieldBZ.Classification.SegmentFullJacquet

open Langlands.GeneralLinear Langlands.Geometric Langlands.CuspidalSupport
open Langlands.SegmentFullJacquet (blockTensor_blockScalarLevi transport_blockTensor_blockScalarLevi)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- The twist of a supercuspidal representation of `GL_r` by `ν^exponent`,
where `ν = |det|` is the normalized determinant power character. -/
def twistedFactor {r : ℕ}
    (base : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (exponent : ℝ) :
    letI := T.topology
    SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r) :=
  letI := T.topology
  SupercuspidalRep.twist (T.determinantPowerCharacter r exponent)
    (T.isOpen_ker_determinantPowerCharacter r exponent)
    (T.ker_determinant_le_ker_determinantPowerCharacter r exponent) base

/-- The factor family whose block `index` is the twist of `base` by
`ν^(order index)`; the identity order gives the increasing segment factors. -/
abbrev twistedFactors {m r : ℕ}
    (base : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (order : Equiv.Perm (Fin m)) :
    letI := T.topology
    Fin m → SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier) :=
  letI := T.topology
  fun index => (twistedFactor T base ((order index : ℕ) : ℝ)).obj

/-- A supercuspidal representation of `GL_r` has a character by which the
scalar matrices act (admissible Schur lemma). -/
theorem exists_hasScalarCharacter {r : ℕ}
    (base : letI := T.topology
      SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r)) :
    letI := T.topology
    ∃ central : F.Carrierˣ →* ℂˣ,
      Langlands.Classification.HasScalarCharacter base.obj.representation GeneralLinear.scalar
        central := by
  let := T.topology
  have := T.generalLinearTopologicalGroup r
  obtain ⟨character, ⟨_, hCharacter⟩, _⟩ :=
    admissibleSchur_centralCharacter base.obj.representation base.property.2.1 base.property.1
  exact ⟨character.comp scalarToCenter, fun scalarUnit vector =>
    hCharacter (scalarToCenter scalarUnit) vector⟩

private theorem scalar_product {m r : ℕ} (central : F.Carrierˣ →* ℂˣ)
    (order perm : Equiv.Perm (Fin m)) :
    (∏ index : Fin m, ((central * (T.determinantPowerCharacter r
      ((order index : ℕ) : ℝ)).comp GeneralLinear.scalar)
        (separatingEntries T m (perm index)) : ℂˣ).val) =
      segmentScalar T central r m (perm * order.symm : Equiv.Perm (Fin m)) := by
  let weight (index : Fin m) : ℂ := ((central * (T.determinantPowerCharacter r
    (index : ℝ)).comp GeneralLinear.scalar)
      (separatingEntries T m (perm (order.symm index))) : ℂˣ).val
  change _ = ∏ index, weight index
  rw [← Equiv.prod_comp order weight]
  simp only [weight, Equiv.symm_apply_apply]

/-- The separating block scalar acts on the external tensor of the reordered
twisted factors by the segment scalar of the inverse order. -/
theorem tensor_scalar {m r : ℕ} (hr : 0 < r)
    (base : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (central : F.Carrierˣ →* ℂˣ)
    (hCentral : letI := T.topology;
      Langlands.Classification.HasScalarCharacter base.obj.representation GeneralLinear.scalar
        central)
    (order : Equiv.Perm (Fin m)) :
    letI := T.topology
    ∀ vector, (FiniteTensor.externalSmoothObject (twistedFactors T base order)).representation
      (separatingScalar F T m r hr) vector = segmentScalar T central r m order.symm • vector := by
  let := T.topology
  intro vector
  have hScalar := blockTensor_blockScalarLevi (B := BlockShape.uniform m r hr)
    (fun index => Langlands.Classification.hasScalarCharacter_twist
      (T.determinantPowerCharacter r ((order index : ℕ) : ℝ)) hCentral)
    (separatingEntries T m) vector
  have hProduct := (scalar_product (r := r) T central order 1).trans
    (congrArg (fun perm : Equiv.Perm (Fin m) => segmentScalar T central r m perm)
      (one_mul order.symm))
  exact hScalar.trans (congrArg (· • vector) hProduct)

/-- After Weyl transport along a minimal self-conjugating permutation `conjugator`,
the separating block scalar acts on the reordered tensor by the segment scalar of
`blockPerm F conjugator * order.symm`. -/
theorem transported_tensor_scalar {m r : ℕ} (hr : 0 < r)
    (base : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (central : F.Carrierˣ →* ℂˣ)
    (hCentral : letI := T.topology;
      Langlands.Classification.HasScalarCharacter base.obj.representation GeneralLinear.scalar
        central)
    (order : Equiv.Perm (Fin m))
    (conjugator : MinimalConjugatingPermutations (F := F.Carrier) (BlockShape.uniform m r hr)
      (BlockShape.uniform m r hr)) :
    letI := T.topology
    ∀ vector, transport _ _ conjugator.val.val conjugator.property
      (FiniteTensor.externalSmoothObject (twistedFactors T base order)).representation
      (separatingScalar F T m r hr) vector =
        segmentScalar T central r m (blockPerm F conjugator * order.symm :
          Equiv.Perm (Fin m)) • vector := by
  let := T.topology
  intro vector
  exact (transport_blockTensor_blockScalarLevi conjugator.val.val conjugator.property
    (fun index => Langlands.Classification.hasScalarCharacter_twist
      (T.determinantPowerCharacter r ((order index : ℕ) : ℝ)) hCentral)
    (separatingEntries T m) vector).trans
    (congrArg (· • vector) (scalar_product (r := r) T central order (blockPerm F conjugator)))

/-- The external tensor of the reordered twisted factors is irreducible and
cuspidal for the uniform Levi. -/
theorem tensor_irreducible_cuspidal {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (base : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (order : Equiv.Perm (Fin m)) :
    letI := T.topology
    let tensor := FiniteTensor.externalSmoothObject (twistedFactors T base order)
    tensor.IsIrreducible ∧ IsLeviCuspidal (BlockShape.uniform m r hr) tensor.representation :=
  AllFieldBZ.CuspidalSupport.glCuspidalTensor.{uV,uF} F T _ (Nat.mul_pos hm hr)
    (BlockShape.uniform m r hr) (fun index => twistedFactor T base ((order index : ℕ) : ℝ))

end Langlands.AllFieldBZ.Classification.SegmentFullJacquet
