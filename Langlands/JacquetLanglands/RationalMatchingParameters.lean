import Langlands.JacquetLanglands.RegularCentralizerPolynomial
import Langlands.TraceFormula.DivisionRationalOrbitSupport

/-!
# Corresponding rational elements, their centralizers and their localizations

For corresponding elements `g ∈ GL_n(F)` and `g' ∈ Dˣ` of a central division algebra, units
commuting with `g` and units commuting with `g'` are the values `P(g)` and `P(g')` of common
polynomials. If a completion of the algebra is again a division algebra, the images of `g`
and `g'` in the completion correspond.
-/

noncomputable section

set_option autoImplicit false

open Polynomial
open scoped TensorProduct

namespace Langlands.JacquetLanglands

open Langlands.CentralSimple Langlands.TraceFormula

section Units

universe u

variable {F : Type u} [Field F] [CharZero F] {D : Type u} [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] {n : ℕ} {g : GeneralLinear n F} {g' : Dˣ}

/-- A unit of `D` commuting with `g'` is `P(g')` for a polynomial `P` such that `P(g)` is an
invertible matrix. -/
theorem Corresponds.exists_aeval_units_of_commute_division (h : Corresponds F D g g') (z' : Dˣ)
    (hz' : Commute z'.val g'.val) :
    ∃ (P : F[X]) (z : GeneralLinear n F), aeval g.val P = z.val ∧ aeval g'.val P = z'.val := by
  let B := Subalgebra.centralizer F ({g'.val} : Set D)
  have hmem (y : D) (hy : Commute y g'.val) : y ∈ B :=
    (Subalgebra.mem_centralizer_iff F).mpr fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact hy.eq.symm
  have hinv : Commute (z'⁻¹ : Dˣ).val g'.val :=
    (show Commute z' g' from Units.ext hz'.eq).inv_left.units_val
  let yB : B := ⟨z'.val, hmem _ hz'⟩
  let yB' : B := ⟨(z'⁻¹ : Dˣ).val, hmem _ hinv⟩
  let ι := h.centralizerAlgebraEquiv
  let x := ι.symm yB
  let x' := ι.symm yB'
  have hxx' : x * x' = 1 := by
    rw [← map_mul, ← map_one ι.symm]
    exact congrArg ι.symm (Subtype.ext (Units.mul_inv z'))
  have hx'x : x' * x = 1 := by
    rw [← map_mul, ← map_one ι.symm]
    exact congrArg ι.symm (Subtype.ext (Units.inv_mul z'))
  have hxc : Commute x.val g.val :=
    ((Subalgebra.mem_centralizer_iff F).mp x.property g.val (Set.mem_singleton _)).symm
  obtain ⟨P, hP⟩ := exists_aeval_eq_of_commute_regularElliptic g h.1 x.val hxc
  refine ⟨P, ⟨x.val, x'.val, congrArg Subtype.val hxx', congrArg Subtype.val hx'x⟩, hP, ?_⟩
  have key := h.centralizerAlgebraEquiv_aeval P x hP.symm
  rw [show h.centralizerAlgebraEquiv x = yB from ι.apply_symm_apply yB] at key
  exact key.symm

/-- An invertible matrix commuting with `g` is `P(g)` for a polynomial `P` such that `P(g')`
is a unit of `D`. -/
theorem Corresponds.exists_aeval_units_of_commute_split (h : Corresponds F D g g')
    (z : GeneralLinear n F) (hz : Commute z.val g.val) :
    ∃ (P : F[X]) (z' : Dˣ), aeval g.val P = z.val ∧ aeval g'.val P = z'.val := by
  let A := Subalgebra.centralizer F ({g.val} : Set (Matrix (Fin n) (Fin n) F))
  have hmem (y : Matrix (Fin n) (Fin n) F) (hy : Commute y g.val) : y ∈ A :=
    (Subalgebra.mem_centralizer_iff F).mpr fun w hw => by
      rw [Set.mem_singleton_iff.mp hw]
      exact hy.eq.symm
  have hinv : Commute (z⁻¹ : GeneralLinear n F).val g.val :=
    (show Commute z g from Units.ext hz.eq).inv_left.units_val
  let xA : A := ⟨z.val, hmem _ hz⟩
  let xA' : A := ⟨(z⁻¹ : GeneralLinear n F).val, hmem _ hinv⟩
  let ι := h.centralizerAlgebraEquiv
  have hyy' : ι xA * ι xA' = 1 := by
    rw [← map_mul, ← map_one ι]
    exact congrArg ι (Subtype.ext (Units.mul_inv z))
  have hy'y : ι xA' * ι xA = 1 := by
    rw [← map_mul, ← map_one ι]
    exact congrArg ι (Subtype.ext (Units.inv_mul z))
  obtain ⟨P, hP⟩ := exists_aeval_eq_of_commute_regularElliptic g h.1 z.val hz
  refine ⟨P, ⟨(ι xA).val, (ι xA').val, congrArg Subtype.val hyy', congrArg Subtype.val hy'y⟩,
    hP, ?_⟩
  exact (h.centralizerAlgebraEquiv_aeval P xA hP.symm).symm

end Units

section Completion

variable {F K A Δ : Type} [Field F] [Field K] [Algebra F K]
  [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ] {n : ℕ}

/-- If `K ⊗ A` is a division algebra `Δ`, the images in `GL_n(K)` and `Δˣ` of a rational
matrix with separable characteristic polynomial and of a rational unit with the same reduced
characteristic polynomial correspond. -/
theorem corresponds_of_divisionChart (t : K ⊗[F] A ≃ₐ[K] Δ) (g : GeneralLinear n F) (g' : Aˣ)
    (γ : GeneralLinear n K) (γ' : Δˣ) (hγ : γ.val = g.val.map (algebraMap F K))
    (hγ' : γ'.val = t (1 ⊗ₜ[F] g'.val)) (hsep : g.val.charpoly.Separable)
    (hchar : g.val.charpoly = reducedCharpoly F A g'.val) : Corresponds K Δ γ γ' := by
  have hcp : γ.val.charpoly = g.val.charpoly.map (algebraMap F K) := by
    rw [hγ, Matrix.charpoly_map]
  have hred : reducedCharpoly K Δ γ'.val = g.val.charpoly.map (algebraMap F K) := by
    rw [hγ', reducedCharpoly_in_completion_chart, hchar]
  have hreg : IsRegular K Δ γ' := by
    change (reducedCharpoly K Δ γ'.val).Separable
    rw [hred]
    exact hsep.map
  have hsepK : γ.val.charpoly.Separable := by
    rw [hcp]
    exact hsep.map
  have hirr : Irreducible γ.val.charpoly := by
    rw [hcp, ← hred, reducedCharpoly_eq_minpoly_of_separable K Δ γ'.val hreg]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  exact ⟨⟨hsepK, hirr⟩, hreg, hcp.trans hred.symm⟩

end Completion

end Langlands.JacquetLanglands
