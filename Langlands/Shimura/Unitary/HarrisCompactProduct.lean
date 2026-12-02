import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Langlands.Shimura.Unitary.HarrisScalarAtDistinguished
import Mathlib.Topology.Maps.Proper.Basic

/-! # The product quotient of the Harris compact directions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open Topology

variable {n : ℕ} {I : Type*} [DecidableEq I] (d : I)

/-- The commuting-factor map onto the Harris `K_∞`. -/
def harrisCompactProduct :
    specialUnitaryCompact n (n - 1) × harrisScalarAtDistinguished n I d →* harrisKInfinity n I d where
  toFun p := harrisDistinguishedCompact d p.1 * p.2.val
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul, mul_assoc]
    congr 1
    rw [← mul_assoc, (harrisDistinguishedCompact_commute_scalar q.1 p.2).eq, mul_assoc]

theorem harrisCompactProduct_surjective (hn : 0 < n) :
    Function.Surjective (harrisCompactProduct (n := n) d) := by
  intro k
  obtain ⟨g, h, hgh⟩ := harrisKInfinity_exists_distinguished_mul_scalar hn k
  exact ⟨(g, h), hgh⟩

/-- The block-diagonal determinant-one unitary subgroup is compact. -/
theorem compactSpace_specialUnitaryCompact (p : ℕ) : CompactSpace (specialUnitaryCompact n p) := by
  let f : specialUnitaryCompact n p → Matrix (Fin n) (Fin n) ℂ := fun k => k.val.val
  let J := signatureMatrix n p
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hRange : Set.range f =
      (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ∩
        ({U | U.det = 1} ∩ {U | U * J = J * U}) := by
    ext U
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.val.property.1, k.val.property.2, k.property⟩
    · rintro ⟨hu, hd, hc⟩
      exact ⟨⟨⟨U, hu, hd⟩, hc⟩, rfl⟩
  have hdet : IsClosed {U : Matrix (Fin n) (Fin n) ℂ | U.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  have hcomm : IsClosed {U : Matrix (Fin n) (Fin n) ℂ | U * J = J * U} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine ⟨hf.isCompact_iff.mpr ?_⟩
  rw [Set.image_univ, hRange]
  exact (UnitaryFinitePolynomial.isCompact_unitary n).inter_right (hdet.inter hcomm)

/-- The scalar-at-distinguished subgroup is closed in `K_∞`. -/
theorem isClosed_harrisScalarAtDistinguished (hn : 0 < n) :
    IsClosed (harrisScalarAtDistinguished n I d : Set (harrisKInfinity n I d)) := by
  let a : Fin n := ⟨0, hn⟩
  let : Nonempty (Fin n) := ⟨a⟩
  let f : harrisKInfinity n I d → Matrix (Fin n) (Fin n) ℂ :=
    fun k => harrisMatrixAt d (k : HarrisRealGroup n I d)
  have hf : Continuous f := Units.continuous_val.comp
    ((continuous_harrisMatrixAt d).comp continuous_subtype_val)
  have hs : (harrisScalarAtDistinguished n I d : Set (harrisKInfinity n I d)) =
      {k | f k = (f k a a) • (1 : Matrix (Fin n) (Fin n) ℂ)} := by
    ext k
    rw [SetLike.mem_coe, mem_harrisScalarAtDistinguished_iff, Set.mem_ofPred_eq]
    change (∃ z : ℂˣ, f k = (z : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ↔
      f k = (f k a a) • (1 : Matrix (Fin n) (Fin n) ℂ)
    constructor
    · rintro ⟨z, hz⟩
      have ha : f k a a = (z : ℂ) := by rw [hz]; simp
      exact ha.symm ▸ hz
    · intro hk
      have hne : f k a a ≠ 0 := by
        intro h
        have hu : f k = 0 := by simpa [h] using hk
        exact (harrisMatrixAt d (k : HarrisRealGroup n I d)).ne_zero hu
      exact ⟨Units.mk0 _ hne, hk⟩
  rw [hs]
  exact isClosed_eq hf ((hf.matrix_elem a a).smul continuous_const)

/-- Multiplication of the commuting factors gives a topological quotient onto `K_∞`. -/
theorem isQuotientMap_harrisCompactProduct (hn : 0 < n) :
    IsQuotientMap (harrisCompactProduct (n := n) d) := by
  let K := harrisKInfinity n I d
  let Kd := specialUnitaryCompact n (n - 1)
  let H := harrisScalarAtDistinguished n I d
  let inc := harrisDistinguishedCompact (n := n) d
  let : CompactSpace Kd := compactSpace_specialUnitaryCompact (n := n) (n - 1)
  have hc : Continuous inc := continuous_harrisDistinguishedCompact d
  let e : Kd × K ≃ₜ Kd × K :=
    { toFun := fun p => (p.1, inc p.1 * p.2)
      invFun := fun p => (p.1, (inc p.1)⁻¹ * p.2)
      left_inv := fun p => Prod.ext rfl (by simp)
      right_inv := fun p => Prod.ext rfl (by simp)
      continuous_toFun := continuous_fst.prodMk ((hc.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk ((hc.comp continuous_fst).inv.mul continuous_snd) }
  have hH : IsClosedEmbedding (Subtype.val : H → K) :=
    IsClosedEmbedding.subtypeVal (isClosed_harrisScalarAtDistinguished d hn)
  have hEmb : IsClosedMap (Prod.map (id : Kd → Kd) (Subtype.val : H → K)) :=
    (isProperMap_id.prodMap hH.isProperMap).isClosedMap
  apply IsClosedMap.isQuotientMap _ _ (harrisCompactProduct_surjective d hn)
  · change IsClosedMap (Prod.snd ∘ e ∘ Prod.map (id : Kd → Kd) (Subtype.val : H → K))
    exact isClosedMap_snd_of_compactSpace.comp (e.isClosedMap.comp hEmb)
  · exact (hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

end Langlands.Shimura
