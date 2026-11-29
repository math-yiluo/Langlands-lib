import Langlands.Global.AdelicWeakConstantTermPairingPolynomials
import Langlands.Global.AdelicIntertwiningImaginaryUnitarityReduction

/-! # Finite unitary components of a weak constant term -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F]

/-- An exponent with zero real part is the imaginary parameter of a real parameter. -/
theorem exists_imaginaryParameter_of_realPart_eq_zero
    {P : GroupScheme (Spec (CommRingCat.of F))} {lam : ComplexCharacterParameter F P}
    (h : parameterRealPart F P lam = 0) :
    ∃ y : RealCharacterParameter F P, imaginaryParameter F P y = lam := by
  let im : ComplexCharacterParameter F P →ₗ[ℝ] RealCharacterParameter F P :=
    AlgebraTensorModule.map Complex.imLm LinearMap.id
  have hSplit (z : ComplexCharacterParameter F P) :
      z = realToComplexParameter P (parameterRealPart F P z) + imaginaryParameter F P (im z) := by
    induction z using TensorProduct.inductionOn with
    | tmul t χ =>
      simp only [im, parameterRealPart_tmul, realToComplexParameter_tmul, AlgebraTensorModule.map_tmul,
        Complex.imLm_coe, LinearMap.id_coe, id_eq, imaginaryParameter,
        LinearMap.toSpanSingleton_apply, Complex.real_smul, ← TensorProduct.add_tmul]
      exact congrArg (fun z : ℂ => z ⊗ₜ[ℤ] χ) (Complex.re_add_im t).symm
    | add x y hx hy =>
      simp only [map_add]
      conv_lhs => rw [hx, hy]
      abel
  exact ⟨im lam, by simpa only [h, map_zero, zero_add] using (hSplit lam).symm⟩

/-- A weak constant term has a finite listing of its unitary components by real frequencies.
Component integrability gives the integrable pairings of every listed component. -/
def WeakConstantTermUnitaryComponentsStatement : Prop :=
  WeakConstantTermComponentPairingIntegrableStatement →
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom],
  ∀ (K : Subgroup (AdelicGroupPoints F G)) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho →
  ∀ (fam : StandardParabolicFamily F G) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (Φ : AdelicGroupPoints F G → ℂ),
    IsLogSquareIntegrableAutomorphicForm F G K rho hsmooth hcalc Φ →
  ∀ (P : StandardIndex F G fam.i fam.ν) (ψ : AdelicGroupPoints F G → ℂ),
    fam.IsWeakConstantTerm hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho P Φ ψ →
    ∃ (m : ℕ) (freq : Fin m → RealCharacterParameter F (fam.P P))
      (forms : Fin m → AdelicGroupPoints F G → ℂ),
      Function.Injective freq ∧ ψ = ∑ j, forms j ∧
      (∀ j, fam.HasExponent P (imaginaryParameter F (fam.P P) (freq j)) (forms j)) ∧
      (∀ j, fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho P (forms j)) ∧
      ∀ (j : Fin m) (φ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc (fam.p P) (fam.iU P) (fam.l P) φ →
        ∀ x ∈ fam.positiveSplitComponent P,
          Integrable (fam.squareIntegrablePairingIntegrand K P x φ (forms j))
            (fam.squareIntegrablePairingMeasure K hK.isCompact P)

theorem weakConstantTermUnitaryComponents : WeakConstantTermUnitaryComponentsStatement := by
  classical
  intro hConv F _ _ G _ _ _ K N d rho hsmooth hcalc hmax hrho fam hK Φ hΦ P ψ hψ
  obtain ⟨s, component, hDec, hSum⟩ := hψ
  let t := s.filter (fun lam => parameterRealPart F (fam.P P) lam = 0)
  let e := (Fintype.equivFin ↥t).symm
  have hMem (j : Fin (Fintype.card ↥t)) : (e j).val ∈ s :=
    (Finset.mem_filter.mp (e j).property).1
  have hUnit (j : Fin (Fintype.card ↥t)) : parameterRealPart F (fam.P P) (e j).val = 0 :=
    (Finset.mem_filter.mp (e j).property).2
  choose freq hFreq using fun j => exists_imaginaryParameter_of_realPart_eq_zero (hUnit j)
  let forms (j : Fin (Fintype.card ↥t)) := component (e j).val
  refine ⟨_, freq, forms, ?_, ?_, ?_, fun j => hDec.automorphic _ (hMem j), ?_⟩
  · intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hFreq i, ← hFreq j, h]
  · rw [hSum, StandardParabolicFamily.unitaryExponentSum]
    change (∑ lam ∈ t, component lam) = ∑ j, component (e j).val
    rw [Finset.sum_subtype (p := fun lam => lam ∈ t) t (by simp) component]
    exact (Equiv.sum_comp e (fun lam : ↥t => component lam.val)).symm
  · intro j
    rw [hFreq j]
    exact hDec.exponent _ (hMem j)
  · intro j φ hφ x hx
    exact hConv F G fam.connectedReductive K rho hsmooth hcalc hmax hrho fam hK Φ hΦ P s component
      hDec _ (hMem j) (hUnit j) φ hφ x hx

end Langlands.Global
