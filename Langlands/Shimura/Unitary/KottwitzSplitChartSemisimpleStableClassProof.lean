import Langlands.LinearAlgebra.MatrixConjugacyDescent
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints
import Langlands.Shimura.Unitary.KottwitzSplitChartSingularParts

/-! # Stable conjugacy at semisimple elements of a split chart -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality TraceFormula

section Conjugacy

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

/-- Geometric conjugacy descends to an invertible intertwiner in each local matrix factor. -/
private theorem exists_place_intertwiner (C : GeometricChart c θ)
    {x y : LocalPoints σ (rationalPrimePlace p)} (hxy : IsStablyConjugate y x)
    (q : FinitePlacesAbove K (rationalPrimePlace p)) :
    ∃ z : GL (Fin n) (q.1.adicCompletion K),
      chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) q *
          (z : Matrix (Fin n) (Fin n) (q.1.adicCompletion K)) =
        (z : Matrix (Fin n) (Fin n) (q.1.adicCompletion K)) *
          chartEquiv c.charts (y.1.1 : BaseField p ⊗[ℚ] A) q := by
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ q
  obtain ⟨g, hg⟩ := hxy
  have hmul : baseGeometricPoints x * g = g * baseGeometricPoints y :=
    inv_mul_eq_iff_eq_mul.mp (by simpa only [mul_assoc] using hg)
  let ev : (PadicAlgCl p ⊗[ℚ] A) →+* Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
    (Pi.evalRingHom _ i).comp C.coordinates.toRingHom
  have hprod (a b : GeometricPoints σ p) :
      ev ↑(a * b).1.1 = ev ↑a.1.1 * ev ↑b.1.1 := by
    change ev (↑(a.1.1 * b.1.1)) = ev ↑a.1.1 * ev ↑b.1.1
    rw [Units.val_mul, map_mul]
  have hbase (a : LocalPoints σ (rationalPrimePlace p)) :
      ev ↑(baseGeometricPoints a).1.1 =
        (chartEquiv c.charts (a.1.1 : BaseField p ⊗[ℚ] A) (harrisPlace p θ i)).map
          (C.placeEmbedding i) := by
    change C.coordinates ((baseGeometricPoints a).1.1 : PadicAlgCl p ⊗[ℚ] A) i = _
    simpa only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply] using
      pointMatrices_baseGeometricPoints C a i
  have hmat := congrArg (fun a : GeometricPoints σ p => ev ↑a.1.1) hmul
  simp only [hprod, hbase] at hmat
  let : Infinite ((harrisPlace p θ i).1.adicCompletion K) :=
    Infinite.of_injective _ (algebraMap K ((harrisPlace p θ i).1.adicCompletion K)).injective
  exact Langlands.LinearAlgebra.exists_units_intertwiner_of_map (C.placeEmbedding i)
    (Units.map ev.toMonoidHom g.1.1) hmat

/-- In the split group, upper-place intertwiners and equality of multipliers give a
local conjugator. -/
private theorem conjugate_of_isStablyConjugate (hsplit : IsSplitAbovePrime E K p)
    (C : GeometricChart c θ) {x y : LocalPoints σ (rationalPrimePlace p)}
    (hxy : IsStablyConjugate y x) :
    IsTwistedConjugate ⊤ (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x y := by
  classical
  have hconj := fun q : {q : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E q} =>
    exists_place_intertwiner C hxy q.1
  choose z hz using hconj
  let upper : (UpperMatrices E K n p)ˣ := MulEquiv.piUnits.symm z
  refine ⟨(basePointsEquiv c hsplit).symm (upper, 1), Subgroup.mem_top _, ?_⟩
  rw [MonoidHom.id_apply, mul_assoc, inv_mul_eq_iff_eq_mul]
  apply (basePointsEquiv c hsplit).injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
  apply Prod.ext
  · apply Units.ext
    funext q
    rw [Prod.fst_mul, Prod.fst_mul, Units.val_mul, Units.val_mul, Pi.mul_apply, Pi.mul_apply,
      basePointsEquiv_fst_val, basePointsEquiv_fst_val]
    exact hz q
  · rw [Prod.snd_mul, Prod.snd_mul, mul_one, one_mul, basePointsEquiv_snd, basePointsEquiv_snd]
    exact Units.ext (multiplier_eq_of_isStablyConjugate hxy)

end Conjugacy

/-- The stable class of a semisimple point of the base group of a split chart is one
ordinary conjugacy class. -/
theorem splitChartSemisimpleStableClass :
    SplitChartSemisimpleStableClassStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B hunr hj
    gamma hss x y hx hy
  obtain ⟨g, hg⟩ := hx
  obtain ⟨g', hg'⟩ := hy
  have hxy : IsStablyConjugate y x := by
    refine ⟨g * g'⁻¹, ?_⟩
    calc
      (g * g'⁻¹)⁻¹ * baseGeometricPoints x * (g * g'⁻¹) =
          g' * (g⁻¹ * baseGeometricPoints x * g) * g'⁻¹ := by group
      _ = baseGeometricPoints y := by
        rw [hg, ← hg']
        group
  exact conjugate_of_isStablyConjugate hsplit D.geometric hxy

end Langlands.Shimura.KottwitzLocal
