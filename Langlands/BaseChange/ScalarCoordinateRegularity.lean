import Langlands.Weil.Representation.Semisimplification
import Langlands.JacquetLanglands.RegularElliptic

/-! # Characteristic polynomials of scalar-coordinate factors -/

noncomputable section

namespace Langlands.BaseChange

open _root_.Matrix JacquetLanglands

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {r d : ℕ}

private theorem charpoly_dvd_of_quotient
    (A : Matrix (Fin r) (Fin r) L) (B : Matrix (Fin d) (Fin d) L)
    (q : (Fin r → L) →ₗ[L] (Fin d → L)) (hq : Function.Surjective q)
    (hint : ∀ v, q (A *ᵥ v) = B *ᵥ q v) : B.charpoly ∣ A.charpoly := by
  let W := LinearMap.ker q
  have hw : W ≤ W.comap A.toLin' := by
    intro v hv
    change q (A *ᵥ v) = 0
    rw [hint, show q v = 0 from hv, mulVec_zero]
  let e := q.quotKerEquivOfSurjective hq
  have he : e.conj (W.mapQ W A.toLin' hw) = B.toLin' := by
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := hq y
    change e ((W.mapQ W A.toLin' hw) (e.symm (q v))) = _
    rw [show e.symm (q v) = W.mkQ v from
      e.symm_apply_apply (W.mkQ v)]
    exact hint v
  rw [← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin', ← he, LinearEquiv.charpoly_conj,
    FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W A.toLin' hw]
  exact dvd_mul_left _ _

/-- The characteristic polynomial of a quotient operator over an extension
field divides the scalar extension of the original characteristic polynomial. -/
def ScalarCoordinateCharpoly (F L : Type*) [Field F] [Field L] [Algebra F L] : Prop :=
  ∀ (r d : ℕ) (A : Matrix (Fin r) (Fin r) F) (B : Matrix (Fin d) (Fin d) L)
    (q : (Fin r → F) →ₗ[F] (Fin d → L)), Function.Surjective q →
    (∀ v, q (A *ᵥ v) = B *ᵥ q v) → B.charpoly ∣ A.charpoly.map (algebraMap F L)


theorem scalarCoordinateCharpoly : ScalarCoordinateCharpoly F L := by
  intro r d A B q hq hint
  let φ := algebraMap F L
  let P : Matrix (Fin d) (Fin r) L := Matrix.of fun i j => q (Pi.single j 1) i
  have he (v : Fin r → F) : P *ᵥ (φ ∘ v) = q v := by
    have hv : ∑ j : Fin r, v j • (Pi.single j 1 : Fin r → F) = v := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv => rhs; rw [← hv, map_sum]
    funext i
    simp only [mulVec, dotProduct, P, of_apply, Function.comp_apply, Finset.sum_apply,
      map_smul, Pi.smul_apply, φ]
    simp only [Algebra.smul_def]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hs : Function.Surjective P.mulVecLin := by
    intro y
    obtain ⟨v, rfl⟩ := hq y
    exact ⟨φ ∘ v, he v⟩
  have hP : P * A.map φ = B * P := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have hi : (Pi.single i 1 : Fin r → L) = φ ∘ (Pi.single i 1 : Fin r → F) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hi, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← show φ ∘ (A *ᵥ Pi.single i 1) = A.map φ *ᵥ (φ ∘ Pi.single i 1) from
        funext (φ.map_mulVec _ _), he, he, hint]
  rw [← Matrix.charpoly_map]
  apply charpoly_dvd_of_quotient _ _ P.mulVecLin hs
  intro v
  change P *ᵥ (A.map φ *ᵥ v) = B *ᵥ (P *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP]

/-- Regular semisimplicity descends to every factor identified by the given
linear coordinates. -/
theorem regularSemisimple_scalarCoordinate {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, Algebra F (L i)] {d : ι → ℕ}
    (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (A : GeneralLinear r F) (B : ∀ i, GeneralLinear (d i) (L i))
    (he : ∀ v i, e (A.val *ᵥ v) i = (B i).val *ᵥ e v i)
    (hA : IsRegularSemisimple A) (i : ι) : IsRegularSemisimple (B i) := by
  classical
  let q : (Fin r → F) →ₗ[F] (Fin (d i) → L i) := (LinearMap.proj i).comp e.toLinearMap
  have hq : Function.Surjective q := by
    intro y
    refine ⟨e.symm (Pi.single i y), ?_⟩
    change e (e.symm _) i = y
    rw [e.apply_symm_apply, Pi.single_eq_same]
  have hd := scalarCoordinateCharpoly r (d i) A.val (B i).val q hq (fun v => he v i)
  exact Polynomial.Separable.of_dvd hA.map hd

end Langlands.BaseChange
