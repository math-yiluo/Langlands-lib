import Langlands.Endoscopy.GenericIntertwining.CompactPower
import Langlands.Endoscopy.Classical.TitsLinearProof
import Langlands.LocalField.SmoothCharacterNormProof
import Langlands.Group.GL.UnramifiedCharacter

/-! # Generation by compact subgroups and block scalars in type A -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration
open GeneralLinear ClassicalTits ClassicalTits.Linear Matrix.GeneralLinearGroup
open LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField
open private pos_iff from Langlands.Endoscopy.Classical.TitsLinearProof

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ} (B : BlockShape n)

theorem compact_kernel (T : F.TopologicalData) :
    letI := T.topology
    IsCompact (T.ordUnits.ker : Set F.Carrierˣ) := by
  let := T.topology
  have h : (T.ordUnits.ker : Set F.Carrierˣ) =
      {u : F.Carrierˣ | T.normalizedAbs u = 1} := by
    ext u
    exact T.ord_eq_zero_iff_normalizedAbs u
  rw [h]
  exact T.isCompact_normalizedAbs_eq_one_units

theorem continuous_scalar {K : Type*} [Field K] [TopologicalSpace K] (r : ℕ) :
    Continuous (scalar (Fin r) (R := K)) := by
  apply Units.continuous_iff.mpr
  exact ⟨(continuous_pi fun _ : Fin r => Units.continuous_val).matrix_diagonal,
    (continuous_pi fun _ : Fin r => Units.continuous_coe_inv).matrix_diagonal⟩

/-- The cocharacter of a single block of the standard Levi. -/
def blockAxis (i : Fin B.length) : (level B).splitCenter := by
  refine ⟨fun a => if B.coordinateBlock a = i then 1 else 0, rfl, ?_⟩
  intro r hr
  obtain ⟨a, b, ⟨_, he⟩, rfl⟩ := (pos_iff B r).mp hr
  change B.coordinateBlock a = B.coordinateBlock b at he
  simp only [sub_dotProduct, axis, single_dotProduct, one_mul, he, sub_self]

theorem read_block (i : Fin B.length) (π : F.Carrierˣ) :
    (frame F n).read ((B.leviEquiv F.Carrier)
      (Pi.mulSingle i (scalar (Fin (B.size i)) π))).val =
      torus .linear F.Carrier (blockAxis B i).val π := by
  let g : B.Levi F.Carrier := Pi.mulSingle i (scalar (Fin (B.size i)) π)
  change (B.leviEmbedding F.Carrier g).val = Matrix.diagonal
    (fun j : Fin n => π.val ^ exponent .linear (blockAxis B i).val j)
  ext x y
  obtain ⟨⟨j, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective y
  change B.leviEmbedding F.Carrier g (B.index j a) (B.index l b) = _
  by_cases h : j = l
  · subst l
    rw [B.leviEmbedding_apply_same]
    have e : B.indexEquiv ⟨j, a⟩ = B.indexEquiv ⟨j, b⟩ ↔ a = b :=
      (B.index j).injective.eq_iff
    have he : exponent .linear (blockAxis B i).val (B.indexEquiv ⟨j, a⟩) =
        if j = i then 1 else 0 := by
      simp [exponent, blockAxis, BlockShape.coordinateBlock]
    rw [Matrix.diagonal_apply, he]
    by_cases hj : j = i
    · subst j
      simp [g, Matrix.scalar_apply, Matrix.diagonal_apply, e]
    · simp [g, hj, Matrix.one_apply, e]
  · rw [B.leviEmbedding_apply_ne _ _ a b h, Matrix.diagonal_apply_ne]
    exact fun he => h (congrArg Sigma.fst (B.indexEquiv.injective he))

theorem linear (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π) :
    TorusGeneration (frame F n) (level B) (B.leviSubgroup F.Carrier) π := by
  let f := (B.leviEquiv F.Carrier).toMonoidHom
  apply of_surjective f (B.leviEquiv F.Carrier).surjective
  refine blocks (r := B.size) f F.canonicalTopologicalData.ordUnits
    (compact_kernel F _) π hp ?_ ?_
  · intro i
    have h : Continuous f := (B.leviEmbeddingContinuous F.Carrier).continuous.subtype_mk _
    exact h.comp ((continuous_mulSingle i).comp (continuous_scalar (B.size i)))
  · exact fun i => ⟨_, (blockAxis B i).property, read_block F B i π⟩

theorem linear_uniformizer : TorusGeneration (frame F n) (level B) (B.leviSubgroup F.Carrier)
    (uniformizerUnit F.canonicalTopologicalData) := by
  apply linear
  rw [uniformizerUnit_ord]
  exact zero_lt_one

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization.TorusGeneration
