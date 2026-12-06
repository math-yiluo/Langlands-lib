import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Langlands.Shimura.Unitary.KottwitzSplitChartCoordinates

/-! # Semisimple matrix coordinates of split local points -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

/-- The matrix of a geometric point in each chart acts semisimply on column vectors. -/
def HasSemisimpleGeometricCoordinates (C : GeometricChart c θ) (y : GeometricPoints σ p) :
    Prop :=
  ∀ i, IsSemisimpleMatrix (pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) y i)

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- Any geometric point conjugate to a semisimple base point has semisimple matrix coordinates. -/
theorem hasSemisimpleGeometricCoordinates_of_conj (C : GeometricChart c θ)
    {gamma : LocalPoints σ (rationalPrimePlace p)} {y : GeometricPoints σ p}
    (hss : IsSemisimple C gamma) {g : GeometricPoints σ p}
    (hg : g⁻¹ * y * g = baseGeometricPoints gamma) :
    HasSemisimpleGeometricCoordinates C y := by
  obtain ⟨s, hs⟩ := hss
  have hdiag : (g * s)⁻¹ * y * (g * s) = s⁻¹ * baseGeometricPoints gamma * s := by
    rw [← hg]
    simp only [mul_inv_rev, mul_assoc]
  intro i
  let ev : (PadicAlgCl p ⊗[ℚ] A) →* Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
    ((Pi.evalRingHom _ i).comp C.coordinates.toRingHom).toMonoidHom
  let M := Units.map ev (g * s).1.1
  have hM : pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) (s⁻¹ * baseGeometricPoints gamma * s) i =
      (M⁻¹).val * pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) y i * M.val := by
    rw [← hdiag]
    simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
    change ev (↑((g * s).1.1⁻¹ * y.1.1 * (g * s).1.1)) = _
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul]
    rfl
  let D := pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) (s⁻¹ * baseGeometricPoints gamma * s) i
  have hd : D = Matrix.diagonal (fun k => D k k) := by
    ext k l
    by_cases h : k = l
    · subst l
      simp
    · exact (hs i k l h).trans (Matrix.diagonal_apply_ne _ h).symm
  apply (isSemisimple_toLin'_conj_iff M _).mp
  rw [← hM]
  change IsSemisimpleMatrix D
  rw [hd]
  exact isSemisimple_toLin'_diagonal _

omit [IsScalarTower E K A] [Module.Finite ℚ A] in
/-- Semisimplicity descends to the matrix charts over the completed coefficient fields. -/
theorem isSemisimple_chart_of_isStablyConjugate (C : GeometricChart c θ)
    {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple C gamma) (hx : IsStablyConjugate gamma x)
    (q : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsSemisimpleMatrix (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) q) := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ q
  have h := hasSemisimpleGeometricCoordinates_of_conj C hss hg i
  rw [pointMatrices_baseGeometricPoints] at h
  let F := (harrisPlace p θ i).1.adicCompletion K
  let : CharZero F := Algebra.charZero_of_charZero K F
  exact (isSemisimple_toLin'_map_iff (C.placeEmbedding i) _).mp h

omit [IsScalarTower E K A] in
/-- At each upper place, the matrix coordinate of a point in the stable class of a semisimple
base point acts semisimply. -/
theorem isSemisimple_baseCoordinates (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (hsplit : IsSplitAbovePrime E K p) {gamma x : LocalPoints σ (rationalPrimePlace p)}
    (hss : IsSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (q : UpperPlace E K p) : IsSemisimpleMatrix ((baseCoordinates c hsplit x).1 q).val :=
  isSemisimple_chart_of_isStablyConjugate D.geometric hss hx q.1

end Langlands.Shimura.KottwitzLocal
