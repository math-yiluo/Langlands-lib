import Langlands.Shimura.Unitary.SignatureUnitaryConnected
import Langlands.Shimura.Unitary.SignatureUnitaryTorusCharacters
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Topology of the determinant-one signature group and its diagonal torus
-/

noncomputable section

namespace Langlands.Shimura

variable {n : ℕ} (r : ℕ)

local notation "U" => signatureUnitary n r
local notation "S" => signatureDetOne n r
local notation "T₁" => signatureDetOneTorus n r

theorem continuous_signatureDeterminant : Continuous (signatureDeterminant n r) :=
  ((Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det).comp
    continuous_subtype_val).subtype_mk _

theorem continuous_signatureCircleDiagonal :
    Continuous (signatureCircleDiagonal (n := n) r) := by
  have hval : Continuous fun z : Fin n → Circle => (signatureCircleDiagonal r z).val.val := by
    simp only [signatureCircleDiagonal_matrix]
    apply continuous_matrix
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      exact continuous_subtype_val.comp (continuous_apply i)
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact continuous_const
  have hinv (z : Fin n → Circle) :
      ((signatureCircleDiagonal r z).val⁻¹).val = (signatureCircleDiagonal r z⁻¹).val.val :=
    (congrArg (fun u : U => u.val.val) (map_inv (signatureCircleDiagonal r) z)).symm
  refine (Units.continuous_iff.mpr ⟨hval, ?_⟩).subtype_mk _
  simp only [hinv]
  exact hval.comp continuous_inv

private def circleCoordinateSection (i : Fin n) (z : Circle) : Fin n → Circle :=
  fun j => if j = i then z else 1

private theorem continuous_circleCoordinateSection (i : Fin n) :
    Continuous (circleCoordinateSection i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [circleCoordinateSection, ite_eq_left h]
    exact continuous_id
  · simp only [circleCoordinateSection, ite_eq_right h]
    exact continuous_const

private theorem circleCoordinateSection_one (i : Fin n) :
    circleCoordinateSection i 1 = 1 := by
  ext j
  simp [circleCoordinateSection]

private theorem circleCoordinateProduct_section (i : Fin n) (z : Circle) :
    circleCoordinateProduct n (circleCoordinateSection i z) = z := by
  change (∏ j, if j = i then z else 1) = z
  simp

/-- Every determinant-one matrix is joined to the identity through determinant-one
matrices of the same signature group. -/
theorem exists_signatureDetOne_curve (hn : 0 < n) (g : S) :
    ∃ γ : ℝ → S, Continuous γ ∧ γ 0 = 1 ∧ γ 1 = g := by
  obtain ⟨η, hη, hη0, hη1⟩ := exists_signatureUnitary_curve r g.val
  let i : Fin n := ⟨0, hn⟩
  let δ (z : Circle) : U := signatureCircleDiagonal r (circleCoordinateSection i z)
  have hδ (z : Circle) : signatureDeterminant n r (δ z) = z :=
    (signatureDeterminant_circleDiagonal r _).trans (circleCoordinateProduct_section i z)
  have hδ1 : δ 1 = 1 := by
    simp only [δ, circleCoordinateSection_one, map_one]
  let γ (t : ℝ) : S := ⟨(δ (signatureDeterminant n r (η t)))⁻¹ * η t, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hδ, inv_mul_cancel]⟩
  refine ⟨γ, ?_, ?_, ?_⟩
  · have hc : Continuous δ :=
      (continuous_signatureCircleDiagonal r).comp (continuous_circleCoordinateSection i)
    exact (((hc.comp ((continuous_signatureDeterminant r).comp hη)).inv).mul hη).subtype_mk _
  · apply Subtype.ext
    change (δ (signatureDeterminant n r (η 0)))⁻¹ * η 0 = 1
    rw [hη0, map_one, hδ1, inv_one, mul_one]
  · apply Subtype.ext
    change (δ (signatureDeterminant n r (η 1)))⁻¹ * η 1 = g.val
    rw [hη1, MonoidHom.mem_ker.mp g.property, hδ1, inv_one, one_mul]

theorem signatureDetOne_pathConnectedSpace (hn : 0 < n) : PathConnectedSpace S := by
  have h (g : S) : Joined 1 g := by
    obtain ⟨γ, hc, h0, h1⟩ := exists_signatureDetOne_curve r hn g
    exact ⟨⟨⟨γ ∘ Subtype.val, hc.comp continuous_subtype_val⟩, h0, h1⟩⟩
  exact ⟨⟨1⟩, fun g h' => (h g).symm.trans (h h')⟩

private theorem continuous_circleCoordinateProduct : Continuous (circleCoordinateProduct n) :=
  continuous_finsetProd Finset.univ fun j _ => continuous_apply j

/-- The coordinate kernel is a closed subspace of a finite product of circles. -/
theorem compactSpace_circleCoordinateProduct_ker : CompactSpace (circleCoordinateProduct n).ker := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_singleton.preimage continuous_circleCoordinateProduct).isCompact

private theorem continuous_signatureDetOneTorusEquiv :
    Continuous (signatureDetOneTorusEquiv (n := n) r) :=
  (((continuous_signatureCircleDiagonal r).comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Circle coordinates are homeomorphic to the determinant-one diagonal torus. -/
def signatureDetOneTorusHomeomorph : (circleCoordinateProduct n).ker ≃ₜ T₁ :=
  letI := compactSpace_circleCoordinateProduct_ker (n := n)
  (signatureDetOneTorusEquiv r).toEquiv.toHomeomorphOfContinuousClosed
    (continuous_signatureDetOneTorusEquiv r) (continuous_signatureDetOneTorusEquiv r).isClosedMap

theorem compactSpace_signatureDetOneTorus : CompactSpace T₁ := by
  let _ := compactSpace_circleCoordinateProduct_ker (n := n)
  exact (signatureDetOneTorusEquiv r).surjective.compactSpace
    (continuous_signatureDetOneTorusEquiv r)

/-- Dividing out the coordinate product in one coordinate retracts the product
of circles onto the determinant-one torus. -/
theorem signatureDetOneTorus_pathConnectedSpace (hn : 0 < n) : PathConnectedSpace T₁ := by
  let i : Fin n := ⟨0, hn⟩
  let f (z : Fin n → Circle) : (circleCoordinateProduct n).ker :=
    ⟨(circleCoordinateSection i (circleCoordinateProduct n z))⁻¹ * z, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, circleCoordinateProduct_section, inv_mul_cancel]⟩
  have hcont : Continuous f :=
    (((continuous_circleCoordinateSection i).comp continuous_circleCoordinateProduct).inv.mul
      continuous_id).subtype_mk _
  have hsurj : Function.Surjective f := by
    intro z
    refine ⟨z.val, Subtype.ext ?_⟩
    change (circleCoordinateSection i (circleCoordinateProduct n z.val))⁻¹ * z.val = z.val
    rw [MonoidHom.mem_ker.mp z.property, circleCoordinateSection_one, inv_one, one_mul]
  let _ := hsurj.pathConnectedSpace hcont
  exact (signatureDetOneTorusHomeomorph r).pathConnectedSpace

/-- Integral exponent tuples give continuous characters on the diagonal torus. -/
theorem continuous_signatureDetOneTorusCharacter (m : Fin n → ℤ) :
    Continuous (signatureDetOneTorusCharacter r m) :=
  continuous_finsetProd Finset.univ fun j _ =>
    (((continuous_apply j).comp continuous_subtype_val).comp
      (signatureDetOneTorusHomeomorph r).symm.continuous).zpow (m j)

end Langlands.Shimura
