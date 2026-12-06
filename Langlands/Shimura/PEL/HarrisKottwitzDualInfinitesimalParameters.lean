import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Representation.Archimedean.DiagonalEnvelopingFactors
import Langlands.Representation.Archimedean.LowerVermaShiftedCharacter
import Langlands.Shimura.PEL.HarrisKottwitzDualIntegralWeight

/-!
# Infinitesimal characters at the Harris real places

The centre of the enveloping algebra of a matrix place maps into the
centre of the Harris enveloping algebra. Reversing the matrix indices
expresses the contragredient highest weight in the lower Verma convention.
-/

noncomputable section

open NumberField Algebra Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "e" => D.complexLieChartEquiv C
local notation "revM" => Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))

/-- Inclusion of the real place `i` into the complexified Harris Lie algebra,
with indices reversed to match the lower Verma convention. -/
def harrisLowerPlaceLie (i : I) : M →ₗ⁅ℂ⁆ D.complexLieAlgebra :=
  (e).symm.toLieHom.comp ((harrisUnitaryLieInclusion n I).comp
    ((matrixFactorLieInclusion (fun _ : I => n) i).comp (revM).toLieEquiv.toLieHom))

private theorem harrisLowerPlaceLie_chart (i : I) (Y : M) :
    e (harrisLowerPlaceLie D C i Y) = HarrisLieAlgebra.mk 0 (Pi.single i (revM Y)) :=
  (e).apply_symm_apply _

/-- The centre of the enveloping algebra of the reversed matrix place maps
into the full Harris enveloping centre. -/
def harrisLowerPlaceCenter (i : I) : VermaGL.center n →ₐ[ℂ]
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra) :=
  LieEnvelopingEquiv.centerMapOfComplement (harrisLowerPlaceLie D C i)
    (fun X => (revM).symm ((e X).matrices i)) (by
      intro X Y
      apply (e).injective
      change e ⁅X - harrisLowerPlaceLie D C i ((revM).symm ((e X).matrices i)),
        harrisLowerPlaceLie D C i Y⁆ = e 0
      rw [LieEquiv.map_lie, map_sub, map_zero, harrisLowerPlaceLie_chart, harrisLowerPlaceLie_chart,
        AlgEquiv.apply_symm_apply]
      let Xᵢ : I → M := Pi.single i ((e X).matrices i)
      let Yᵢ : I → M := Pi.single i (revM Y)
      let T := e X - HarrisLieAlgebra.mk 0 Xᵢ
      apply HarrisLieAlgebra.ext
      · rw [HarrisLieAlgebra.lie_def]
        change T.factor * 0 - 0 * T.factor = 0
        simp
      · funext j
        change ((e X).matrices j - Xᵢ j) * Yᵢ j - Yᵢ j * ((e X).matrices j - Xᵢ j) = 0
        by_cases hj : j = i
        · subst j
          simp [Xᵢ]
        · simp [Yᵢ, Pi.single_eq_of_ne hj])

private theorem lift_harrisLowerPlaceCenter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ξ : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (i : I) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisLowerPlaceLie D C i)) z =
      UniversalEnvelopingAlgebra.lift ℂ ξ (harrisLowerPlaceCenter D C i z) := by
  have h : UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisLowerPlaceLie D C i)) =
      (UniversalEnvelopingAlgebra.lift ℂ ξ).comp
        (LieEnvelopingEquiv.map (harrisLowerPlaceLie D C i)) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact DFunLike.congr_fun h z.val

private theorem reindex_rev_single (p q : Fin n) :
    revM (Matrix.single p q (1 : ℂ)) = Matrix.single p.rev q.rev 1 := by
  change (Matrix.single p q (1 : ℂ)).submatrix Fin.revPerm.symm Fin.revPerm.symm = _
  simp

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "V" => ℂ ⊗[L] W

/-- The centre of a reversed matrix place acts on a contragredient highest-weight
vector by the lower Verma character of its reversed weight. -/
theorem harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply
    (f : Module.Dual ℂ V) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f)
    (i : I) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ ((harrisCoefficientDualMatrixLie D C ρ).comp
        ((matrixFactorLieInclusion (fun _ : I => n) i).comp (revM).toLieEquiv.toLieHom))
        z f = (VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z) • f := by
  let d := (harrisCoefficientDualMatrixLie D C ρ).comp
    ((matrixFactorLieInclusion (fun _ : I => n) i).comp (revM).toLieEquiv.toLieHom)
  let B := UniversalEnvelopingAlgebra.lift ℂ d
  have hUnit (p q : Fin n) : B (VermaGL.unitU n p q) f =
      harrisCoefficientDualMatrixLie D C ρ (Pi.single i (Matrix.single p.rev q.rev 1)) f := by
    change (UniversalEnvelopingAlgebra.lift ℂ d)
      (UniversalEnvelopingAlgebra.ι ℂ (Matrix.single p q 1)) f = _
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change harrisCoefficientDualMatrixLie D C ρ (Pi.single i (revM (Matrix.single p q 1))) f = _
    rw [reindex_rev_single]
  have hUpper (p q : Fin n) (hpq : q < p) : B (VermaGL.unitU n p q) f = 0 := by
    rw [hUnit]
    apply hf.2.1
    intro j r s hrs
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
      apply Matrix.single_apply_of_ne
      rintro ⟨hr, hs⟩
      rw [← hr, ← hs] at hrs
      exact (not_le_of_gt (Fin.rev_lt_rev.mpr hpq)) hrs
    · rw [Pi.single_eq_of_ne hj]
      rfl
  have hDiag (p : Fin n) : B (VermaGL.unitU n p p) f = (wt i p.rev : ℂ) • f := by
    rw [hUnit]
    have hEntry (j : I) (q : Fin n) :
        (Pi.single i (Matrix.single p.rev p.rev (1 : ℂ)) : GLProd ℂ fun _ : I => n) j q q =
          if j = i then if q = p.rev then 1 else 0 else 0 := by
      by_cases hj : j = i <;> simp [hj, Matrix.single, eq_comm]
    have hsum : (∑ j, ∑ q, (wt j q : ℂ) *
        (Pi.single i (Matrix.single p.rev p.rev (1 : ℂ)) : GLProd ℂ fun _ : I => n) j q q) =
        (wt i p.rev : ℂ) := by
      simp [hEntry, mul_ite, Finset.sum_ite_irrel]
    rw [← hsum]
    apply hf.2.2
    intro j r s hrs
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
      apply Matrix.single_apply_of_ne
      rintro ⟨hr, hs⟩
      exact hrs (hr.symm.trans hs)
    · rw [Pi.single_eq_of_ne hj]
      rfl
  exact VermaShifted.character_action n (fun p => (wt i p.rev : ℂ)) B f hUpper hDiag z

/-- At each place the packet infinitesimal character is the lower Verma
character of the reversed highest weight of the contragredient. -/
theorem harrisPacket_infinitesimalCharacter_at_place
    (P : RealRepresentation.{u,v,w,h} D C) (hP : HasDualInfinitesimalCharacter D C ρ P)
    (f : Module.Dual ℂ V) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f)
    (i : I) (z : VermaGL.center n) :
    UniversalEnvelopingAlgebra.lift ℂ (P.lie.comp (harrisLowerPlaceLie D C i)) z =
      (VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z) • 1 := by
  have hc : UniversalEnvelopingAlgebra.lift ℂ
      ((harrisCoefficientDualLie D ρ).comp (harrisLowerPlaceLie D C i)) z f =
      (VermaShifted.character n (fun p => (wt i p.rev : ℂ)) z) • f :=
    harrisCoefficientDualMatrixLie_lowerVermaCharacter_apply D C ρ f wt hf i z
  obtain ⟨c, hR, hπ⟩ :=
    (hasDualInfinitesimalCharacter_iff_harrisCoefficientDualLie D C ρ P).mp hP
      (harrisLowerPlaceCenter D C i z)
  rw [lift_harrisLowerPlaceCenter D C] at hc ⊢
  rw [hR, LinearMap.smul_apply, Module.End.one_apply] at hc
  rw [hπ, smul_left_injective ℂ hf.1 hc]

omit [NumberField E] [IsTotallyReal E] in
/-- Equality with the lower Verma character is detected by permutation of the
shifted coordinates. The lower shift is translated by \((n-1)/2\) to match
the half-sum of roots in the Harris upper triangular order. -/
theorem character_eq_harrisShiftedWeight_iff
    (wt : I → Fin n → ℤ) (i : I) (μ : Fin n → ℂ) :
    VermaShifted.character n μ = VermaShifted.character n (fun p => (wt i p.rev : ℂ)) ↔
      ∃ s : Equiv.Perm (Fin n), ∀ p,
        μ p + (p.val : ℂ) - ((n : ℂ) - 1) / 2 = (harrisShiftedWeight wt i (s p) : ℂ) := by
  have hShift (p : Fin n) :
      (wt i p.rev : ℂ) + (p.val : ℂ) - ((n : ℂ) - 1) / 2 =
        (harrisShiftedWeight wt i p.rev : ℂ) := by
    have hp : p.val + p.rev.val + 1 = n := by
      have h := p.isLt
      simp only [Fin.val_rev]
      omega
    have hp' : (p.val : ℂ) + (p.rev.val : ℂ) + 1 = (n : ℂ) := by exact_mod_cast hp
    simp only [harrisShiftedWeight]
    push_cast
    linear_combination hp'
  rw [VermaShifted.character_eq_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.trans Fin.revPerm, fun p => ?_⟩
    rw [hs p, hShift]
    rfl
  · rintro ⟨s, hs⟩
    refine ⟨s.trans Fin.revPerm, fun p => ?_⟩
    apply (sub_left_injective :
      Function.Injective (fun x : ℂ => x - ((n : ℂ) - 1) / 2))
    change μ p + (p.val : ℂ) - ((n : ℂ) - 1) / 2 =
      (wt i (s p).rev.rev : ℂ) + ((s p).rev.val : ℂ) - ((n : ℂ) - 1) / 2
    rw [hShift]
    simpa only [Fin.rev_rev] using hs p

end Langlands.Shimura.KottwitzReal
