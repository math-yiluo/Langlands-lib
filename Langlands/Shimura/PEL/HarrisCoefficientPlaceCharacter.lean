import Langlands.Shimura.PEL.HarrisKottwitzCoefficientIntegralWeight
import Langlands.Shimura.PEL.HarrisKottwitzDualInfinitesimalParameters
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal
import Langlands.Shimura.PEL.HarrisCoefficientCentralAction
import Langlands.Representation.Archimedean.CentralWignerLemma
import Langlands.Representation.Archimedean.RightVermaCharacter

/-! # The infinitesimal character of the dual coefficient at each matrix place

See the paired Markdown.
-/

noncomputable section

open NumberField Algebra Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "V" => ℂ ⊗[L] W
local notation "revM" => Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))

/-- The action of the reversed matrix place `i` on the dual of the complex coefficient
module. -/
def harrisCoefficientDualPlaceLie (i : I) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
  (harrisCoefficientDualMatrixLie D C ρ).comp
    ((matrixFactorLieInclusion (fun _ : I => n) i).comp (revM).toLieEquiv.toLieHom)

theorem harrisCoefficientDualPlaceLie_eq_comp (i : I) :
    harrisCoefficientDualPlaceLie D C ρ i =
      ((coefficientDualLie D ρ).comp (normOneLieInclusion D C)).comp
        (harrisMatrixPlaceLie n I i) :=
  rfl

private theorem reindex_rev_single (p q : Fin n) :
    revM (Matrix.single p q (1 : ℂ)) = Matrix.single p.rev q.rev 1 := by
  change (Matrix.single p q (1 : ℂ)).submatrix Fin.revPerm.symm Fin.revPerm.symm = _
  simp

/-- Every central element of `U(𝔤𝔩_n(ℂ))` acts by a scalar at each reversed matrix place
of the dual of an irreducible coefficient. -/
theorem exists_lift_harrisCoefficientDualPlaceLie_eq_smul
    (hρ : IsIrreducibleCoefficient D ρ) [FiniteDimensional L W] (i : I)
    (z : VermaGL.center n) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualPlaceLie D C ρ i) z =
      c • 1 := by
  have hlift : UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualPlaceLie D C ρ i) =
      (UniversalEnvelopingAlgebra.lift ℂ (coefficientDualLie D ρ)).comp
        (LieEnvelopingEquiv.map (harrisLowerPlaceLie D C i)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  let Z := harrisLowerPlaceCenter D C i z
  obtain ⟨b, hb⟩ := D.coefficientLie_central_scalar C ρ hρ (tr_mem_envelopingCenter Z.2)
  refine ⟨b, ?_⟩
  rw [hlift, AlgHom.comp_apply]
  exact contragredient_scalar_of_tr_scalar (D.coefficientLie ρ) Z.1 b hb

/-- At each reversed matrix place the centre acts on the dual coefficient by the lower Verma
character of the reversed contragredient highest weight. -/
theorem lift_harrisCoefficientDualPlaceLie_eq_character
    (hρ : IsIrreducibleCoefficient D ρ) [FiniteDimensional L W]
    (f : Module.Dual ℂ V) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f)
    (i : I) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualPlaceLie D C ρ i) z =
      VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z • 1 := by
  obtain ⟨c, hc⟩ := exists_lift_harrisCoefficientDualPlaceLie_eq_smul D C ρ hρ i z
  have h : UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualPlaceLie D C ρ i) z f =
      VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z • f :=
    harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply D C ρ f wt hf i z
  rw [hc, LinearMap.smul_apply, Module.End.one_apply] at h
  rw [hc, smul_left_injective ℂ hf.1 h]

/-- At each reversed matrix place the centre acts on the dual coefficient by the lower Verma
character of the negated original highest weight, evaluated at the transpose. Evaluation at
an original highest-weight vector is a right highest-weight functional on the dual, for the
coordinates taken in reversed order. -/
theorem lift_harrisCoefficientDualPlaceLie_eq_rightCharacter
    (hρ : IsIrreducibleCoefficient D ρ) [FiniteDimensional L W]
    (x : V) (μ : I → Fin n → ℤ)
    (hx : IsProductHighestWeightVector (harrisCoefficientMatrixLie D C ρ)
      (fun i p => (μ i p : ℂ)) x)
    (i : I) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualPlaceLie D C ρ i) z =
      VermaShifted.character n (fun p => -(μ i p : ℂ)) (VermaShifted.transposeCenter n z) •
        1 := by
  obtain ⟨c, hc⟩ := exists_lift_harrisCoefficientDualPlaceLie_eq_smul D C ρ hρ i z
  let B := UniversalEnvelopingAlgebra.lift ℂ (harrisCoefficientDualPlaceLie D C ρ i)
  let ℓ : Module.Dual ℂ (Module.Dual ℂ V) := Module.Dual.eval ℂ V x
  have hUnit (p q : Fin n) (g : Module.Dual ℂ V) :
      (ℓ ∘ₗ B (VermaGL.unitU n p q)) g =
        -g (harrisCoefficientMatrixLie D C ρ (Pi.single i (Matrix.single p.rev q.rev 1)) x) := by
    change (B (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single p q 1)) g) x = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change -(g (harrisCoefficientMatrixLie D C ρ (Pi.single i (revM (Matrix.single p q 1))) x)) = _
    rw [reindex_rev_single]
  have hℓ : ℓ ≠ 0 := by
    intro h
    apply hx.1
    rw [← Module.forall_dual_apply_eq_zero_iff ℂ x]
    intro φ
    exact LinearMap.congr_fun h φ
  have hu : ∀ p q : Fin n, p < q →
      ℓ ∘ₗ B (VermaGL.unitU n (Fin.revPerm p) (Fin.revPerm q)) = 0 := by
    intro p q hpq
    apply LinearMap.ext
    intro g
    rw [hUnit, LinearMap.zero_apply]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    rw [hx.2.1 _ ?_, map_zero, neg_zero]
    intro j r s hsr
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
      apply Matrix.single_apply_of_ne
      rintro ⟨hr, hs⟩
      rw [← hr, ← hs] at hsr
      exact (not_le_of_gt hpq) hsr
    · rw [Pi.single_eq_of_ne hj]
      rfl
  have hd : ∀ p : Fin n, ℓ ∘ₗ B (VermaGL.unitU n (Fin.revPerm p) (Fin.revPerm p)) =
      (fun p => -(μ i p : ℂ)) p • ℓ := by
    intro p
    apply LinearMap.ext
    intro g
    rw [hUnit]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    have hEntry (j : I) (q : Fin n) :
        (Pi.single i (Matrix.single p p (1 : ℂ)) : GLProd ℂ fun _ : I => n) j q q =
          if j = i then if q = p then 1 else 0 else 0 := by
      by_cases hj : j = i <;> simp [hj, Matrix.single, eq_comm]
    have hsum : (∑ j, ∑ q, (μ j q : ℂ) *
        (Pi.single i (Matrix.single p p (1 : ℂ)) : GLProd ℂ fun _ : I => n) j q q) =
        (μ i p : ℂ) := by
      simp [hEntry, mul_ite, Finset.sum_ite_irrel]
    rw [hx.2.2 _ ?_, hsum]
    · simp only [map_smul, smul_eq_mul, LinearMap.smul_apply]
      change -((μ i p : ℂ) * g x) = -(μ i p : ℂ) * g x
      ring
    · intro j r s hrs
      by_cases hj : j = i
      · subst j
        rw [Pi.single_eq_same]
        apply Matrix.single_apply_of_ne
        rintro ⟨hr, hs⟩
        exact hrs (hr.symm.trans hs)
      · rw [Pi.single_eq_of_ne hj]
        rfl
  rw [hc, VermaShifted.eq_rightCharacter_of_smul_one n Fin.revPerm (fun p => -(μ i p : ℂ)) B ℓ
    hℓ hu hd z hc]

end Langlands.Shimura.KottwitzReal
