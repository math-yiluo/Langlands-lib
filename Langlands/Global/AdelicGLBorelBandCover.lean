import Langlands.Automorphic.RankOneDeterminantBand
import Langlands.Global.AdelicGLBorelWeights
import Langlands.Global.AdelicGLIwasawaWeights
import Langlands.Global.RankinSelberg.UnfoldingWhittaker

/-! # Compact rational reduction of adelic Borel norm bands -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open GeneralLinear NumberField Set
open scoped NNReal Pointwise

universe u

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

local notation "B" => upperTriangularSubgroup r (Adeles F)
local notation "B₀" => upperTriangularSubgroup r F

/-- The diagonal embedding of the rational upper triangular subgroup into the adelic one. -/
def rationalUpperTriangular : B₀ →* B where
  toFun b := ⟨AdelicGL.rational F r b, b.property.map (algebraMap F (Adeles F))⟩
  map_one' := Subtype.ext (map_one (AdelicGL.rational F r))
  map_mul' b c := Subtype.ext (map_mul (AdelicGL.rational F r) b.val c.val)

@[simp] theorem rationalUpperTriangular_val (b : B₀) :
    ((rationalUpperTriangular F r b : B) : AdelicGL F r) = AdelicGL.rational F r b := rfl

theorem upperTriangularDiagonal_mul (b c : B) (i : Fin r) :
    upperTriangularDiagonal F r (b * c) i =
      upperTriangularDiagonal F r b i * upperTriangularDiagonal F r c i := by
  apply Units.ext
  exact diag_mul_of_isUpperTriangular b.property c.property i

@[simp] theorem upperTriangularDiagonal_rational (b : B₀) (i : Fin r) :
    upperTriangularDiagonal F r (rationalUpperTriangular F r b) i =
      diagonalUnits F (diagonalUnit b.val b.property i) := by
  apply Units.ext
  rfl

theorem continuous_borelDiagonal : Continuous (borelDiagonal F r) := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  refine ⟨?_, ?_⟩
  · change Continuous (fun t : Fin r → Ideles F => Matrix.diagonal fun i => (t i).val)
    exact (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i)).matrix_diagonal
  · change Continuous (fun t : Fin r → Ideles F => Matrix.diagonal fun i => ((t i)⁻¹).val)
    exact (continuous_pi fun i => Units.continuous_coe_inv.comp
      (continuous_apply i)).matrix_diagonal

open RankinSelbergGlobal.Unfolding (unitriangularUnit) in
/-- Upper triangular adelic matrices whose diagonal norms lie in a fixed positive interval
have representatives in one compact set under left multiplication by rational upper triangular
matrices. -/
theorem exists_isCompact_borelBandCover (lo hi : ℝ) (hlo : 0 < lo) :
    ∃ C : Set B, IsCompact C ∧
      ∀ b : B, (∀ i, lo ≤ ((upperTriangularNorm F r i b : ℝ≥0) : ℝ) ∧
        ((upperTriangularNorm F r i b : ℝ≥0) : ℝ) ≤ hi) →
        ∃ η : B₀, rationalUpperTriangular F r η * b ∈ C := by
  obtain ⟨K, hK, hcover⟩ := IdeleAbsoluteValue.exists_isCompact_bandCover F lo hi hlo
  obtain ⟨Ω, hΩ, hΩunit, hΩcover⟩ := exists_isCompact_unitriangular_reduction F r
  let u (M : Ω) : B := ⟨unitriangularUnit M.val (hΩunit M.val M.property),
    (hΩunit M.val M.property).1⟩
  have hu : Continuous u := by
    apply Continuous.subtype_mk
    exact Units.continuous_iff.mpr
      ⟨continuous_subtype_val, continuous_subtype_val.matrix_adjugate⟩
  let : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let D : Set (Fin r → Ideles F) := Set.pi Set.univ fun _ => K
  have hD : IsCompact D := isCompact_univ_pi fun _ => hK
  refine ⟨Set.range u * borelDiagonal F r '' D,
    (isCompact_range hu).mul (hD.image (continuous_borelDiagonal F r)), ?_⟩
  intro b hb
  have ha (i : Fin r) := hcover (upperTriangularDiagonal F r b i) (hb i)
  choose a ha using ha
  let a₀ : B₀ := ⟨diagonalGL a, Matrix.blockTriangular_diagonal _⟩
  let b' := rationalUpperTriangular F r a₀ * b
  let t := upperTriangularDiagonal F r b'
  have ht : t ∈ D := by
    intro i _
    change upperTriangularDiagonal F r (rationalUpperTriangular F r a₀ * b) i ∈ K
    rw [upperTriangularDiagonal_mul, upperTriangularDiagonal_rational,
      show diagonalUnit a₀.val a₀.property i = a i by
        apply Units.ext
        exact Matrix.diagonal_apply_eq _ _]
    exact ha i
  let N := b' * (borelDiagonal F r t)⁻¹
  have hN : IsUnitriangular ((N : AdelicGL F r).val) := by
    change IsUnitriangular ((b' : AdelicGL F r).val *
      Matrix.diagonal fun i => ((t i)⁻¹).val)
    exact isUnitriangular_mul_diagonal b'.property t (fun _ => rfl)
  obtain ⟨μ, hμ, hμΩ⟩ := hΩcover _ hN
  let η : B₀ := ⟨unitriangularUnit μ hμ, hμ.1⟩
  let M : Ω := ⟨_, hμΩ⟩
  have hM : u M = rationalUpperTriangular F r η * N := by
    apply Subtype.ext
    apply Units.ext
    rfl
  refine ⟨η * a₀, u M, ⟨M, rfl⟩, borelDiagonal F r t, ⟨t, ht, rfl⟩, ?_⟩
  rw [hM, map_mul]
  change (rationalUpperTriangular F r η * (b' * (borelDiagonal F r t)⁻¹)) *
    borelDiagonal F r t = (rationalUpperTriangular F r η * rationalUpperTriangular F r a₀) * b
  simp only [mul_assoc, inv_mul_cancel, mul_one, b']

end Langlands.Global.PrimitiveAdelicHeight
