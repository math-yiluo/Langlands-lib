import Langlands.Representation.Induction.BlockFactors
import Langlands.Representation.Induction.SmoothGroupTransport
import Langlands.LocalField.CanonicalTransport
import Langlands.VirtualRepresentation.Supercuspidal.FieldTransport

/-!
# Field pullback of normalized block induction

An isomorphism of algebraic p-adic fields over `ℚ_p` induces isomorphisms of
general linear groups that preserve the block parabolic, the Levi projections,
and the positive half-modulus. Applying `precomposeSmoothInducedGroupEquiv`
identifies the pullback of normalized induction with normalized induction of the
pulled-back factors.
-/

noncomputable section

namespace Langlands.PadicField

open GeneralLinear
open VirtualRepresentation.PadicSupercuspidal (continuous_algEquiv)
open scoped NNReal

universe uF uE uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (E : PadicField.{uE} p)
  (e : F.Carrier ≃ₐ[Padic p] E.Carrier)

local notation "T₁" => F.canonicalTopologicalData
local notation "T₂" => E.canonicalTopologicalData

private abbrev blockFieldEquiv (r : ℕ) :
    letI := (T₁).topology
    letI := (T₂).topology
    GeneralLinear r F.Carrier ≃ₜ* GeneralLinear r E.Carrier := by
  letI := (T₁).topology
  letI := (T₂).topology
  exact GeneralLinear.fieldEquiv r e.toRingEquiv (continuous_algEquiv F E e)
    (continuous_algEquiv E F e.symm)

private theorem mem_parabolic_blockFieldEquiv {n : ℕ} (B : BlockShape n)
    (g : GeneralLinear n F.Carrier) :
    blockFieldEquiv F E e n g ∈ B.parabolic E.Carrier ↔ g ∈ B.parabolic F.Carrier := by
  let := (T₁).topology
  let := (T₂).topology
  change g ∈ (B.parabolic E.Carrier).comap (blockFieldEquiv F E e n).toMonoidHom ↔
    g ∈ B.parabolic F.Carrier
  rw [B.parabolic_comap_fieldEquiv e.toRingEquiv
    (continuous_algEquiv F E e) (continuous_algEquiv E F e.symm)]

private def parabolicFieldEquiv {n : ℕ} (B : BlockShape n) :
    B.parabolic F.Carrier ≃* B.parabolic E.Carrier := by
  letI := (T₁).topology
  letI := (T₂).topology
  exact
    { toFun := fun q => ⟨blockFieldEquiv F E e n q,
        (mem_parabolic_blockFieldEquiv F E e B q).mpr q.property⟩
      invFun := fun q => ⟨blockFieldEquiv E F e.symm n q,
        (mem_parabolic_blockFieldEquiv E F e.symm B q).mpr q.property⟩
      left_inv := fun q => Subtype.ext ((blockFieldEquiv F E e n).symm_apply_apply q.val)
      right_inv := fun q => Subtype.ext ((blockFieldEquiv F E e n).apply_symm_apply q.val)
      map_mul' := fun q r => Subtype.ext (map_mul (blockFieldEquiv F E e n) q.val r.val) }

private theorem leviProjection_parabolicFieldEquiv {n : ℕ} (B : BlockShape n)
    (q : B.parabolic F.Carrier) (i : Fin B.length) :
    B.leviProjection E.Carrier (parabolicFieldEquiv F E e B q) i =
      blockFieldEquiv F E e (B.size i) (B.leviProjection F.Carrier q i) := by
  apply Units.ext
  exact Matrix.ext fun _ _ => rfl

private theorem determinantNorm_blockFieldEquiv (r : ℕ) (g : GeneralLinear r F.Carrier) :
    (T₂).determinantNorm r (blockFieldEquiv F E e r g) = (T₁).determinantNorm r g := by
  rw [← Units.val_inj, ← NNReal.coe_inj, TopologicalData.determinantNorm_coe,
    TopologicalData.determinantNorm_coe]
  change (T₂).normalizedAbs ↑(Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map e.toRingEquiv.toRingHom g)) = (T₁).normalizedAbs _
  rw [Matrix.GeneralLinearGroup.map_det]
  exact CanonicalTransport.normalizedAbs_map F E e _

private theorem parabolicHalfModulus_parabolicFieldEquiv {n : ℕ} (B : BlockShape n)
    (q : B.parabolic F.Carrier) :
    (T₂).parabolicHalfModulus B (parabolicFieldEquiv F E e B q) =
      (T₁).parabolicHalfModulus B q := by
  apply Units.ext
  simp only [TopologicalData.parabolicHalfModulus_apply, TopologicalData.leviHalfModulus_apply,
    TopologicalData.leviModulus_apply, leviProjection_parabolicFieldEquiv,
    determinantNorm_blockFieldEquiv]

/-- Precomposition with the entrywise field equivalence identifies actual normalized
product induction with normalized induction of the pulled-back factors. -/
def canonicalNormalizedProductInducedFieldEquiv {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (GeneralLinear (B.size i) E.Carrier) (V i)) :
    letI := (T₁).topology
    letI := (T₂).topology
    Representation.Equiv
      ((E.canonicalNormalizedProductInduced B ρ).comp
        (GeneralLinear.fieldEquiv n e.toRingEquiv (continuous_algEquiv F E e)
          (continuous_algEquiv E F e.symm)).toMonoidHom)
      (F.canonicalNormalizedProductInduced B
        (fun i => (ρ i).comp
          (GeneralLinear.fieldEquiv (B.size i) e.toRingEquiv (continuous_algEquiv F E e)
            (continuous_algEquiv E F e.symm)).toMonoidHom)) := by
  letI := (T₁).topology
  letI := (T₂).topology
  letI := (T₁).generalLinearTopologicalGroup n
  letI := (T₂).generalLinearTopologicalGroup n
  apply Induction.precomposeSmoothInducedGroupEquiv (blockFieldEquiv F E e n)
    (parabolicFieldEquiv F E e B) (fun _ => rfl)
  intro q
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  let pulled := fun i => (ρ i).comp (blockFieldEquiv F E e (B.size i)).toMonoidHom
  change ((T₂).parabolicHalfModulus B (parabolicFieldEquiv F E e B q) : ℂ) •
      B.blockTensor ρ (B.leviProjection E.Carrier (parabolicFieldEquiv F E e B q))
        (PiTensorProduct.tprod ℂ x) =
    ((T₁).parabolicHalfModulus B q : ℂ) •
      B.blockTensor pulled (B.leviProjection F.Carrier q) (PiTensorProduct.tprod ℂ x)
  rw [parabolicHalfModulus_parabolicFieldEquiv, B.blockTensor_tprod, B.blockTensor_tprod]
  simp only [leviProjection_parabolicFieldEquiv]
  rfl

end Langlands.PadicField
