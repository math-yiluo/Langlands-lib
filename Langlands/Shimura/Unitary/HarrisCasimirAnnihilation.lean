import Langlands.Shimura.Unitary.HarrisAdaptedCasimir
import Langlands.Shimura.Unitary.SimilitudeAutomorphicForms
import Langlands.Automorphic.GroupSchemeAutomorphicUniformGrowthReductionProof

/-! # Polynomial annihilation by the Harris sum of squares -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.FiniteVectors Langlands.Automorphic.UniformGrowthReduction

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

private theorem smoothDerivative_mem_stabilizerOrbit (f : D.smoothFunctions)
    (hf : IsFiniteVector (D.archimedeanTranslation C) f)
    (X : D.realLieAlgebra) (hX : X ∈ D.archimedeanCentralizerLie C)
    (g : D.smoothFunctions) (hg : g ∈ orbitSpan (D.archimedeanTranslation C) f) :
    D.smoothDerivative C X g ∈ orbitSpan (D.archimedeanTranslation C) f := by
  let W := orbitSpan (D.archimedeanTranslation C) f
  let : FiniteDimensional ℂ W := hf
  let c (t : ℝ) : D.archimedeanCentralizer C :=
    ⟨D.pointsExp C (t • X),
      D.pointsExp_mem_archimedeanCentralizer C ((D.archimedeanCentralizerLie C).smul_mem t hX)⟩
  refine Langlands.Automorphic.UniformGrowthReduction.mem_of_hasDerivAt D.smoothFunctions.subtype
    Subtype.val_injective W (fun t => D.archimedeanTranslation C (c t) g)
    (fun t => (orbitSubrepresentation (D.archimedeanTranslation C) f).apply_mem_toSubmodule _ hg)
    (D.smoothDerivative C X g) ?_
  intro p
  obtain ⟨Ω, F₀, hΩ, hp, hF₀, hloc⟩ := smoothFunctions_isSmoothIn g p.2 p.1
  have hd := hasDerivAt_of_localModel (C := C) hΩ hF₀ hloc X hp
  have hfun : (fun t : ℝ => D.smoothFunctions.subtype (D.archimedeanTranslation C (c t) g) p) =
      fun t : ℝ => g.val (p.1 * D.pointsExp C (t • X), p.2) := by
    funext t
    exact D.realTranslation_apply_coe
      ((c t : D.archimedeanCentralizer C) : D.rationalInvolution.Points ℝ) g p
  rw [hfun]
  change HasDerivAt _ (D.rightDerivative C X (fun x => g.val (x, p.2)) p.1) 0
  rw [D.rightDerivative_eq_of_localModel hΩ hF₀ hloc X hp]
  exact hd

variable {m : ℕ} (X : Fin m → D.realLieAlgebra)

/-- The square of a real Lie element in the complex enveloping algebra. -/
def harrisEnvelopingSquare (x : D.realLieAlgebra) : D.EnvelopingAlgebra :=
  UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] x) ^ 2

/-- The operator formed by the sum of the squares of the real derivatives. -/
def smoothHarrisSquareSum : Module.End ℂ D.smoothFunctions :=
  D.envelopingAction C (∑ i, D.harrisEnvelopingSquare (X i))

theorem envelopingAction_harrisEnvelopingSquare (x : D.realLieAlgebra) :
    D.envelopingAction C (D.harrisEnvelopingSquare x) = D.smoothDerivative C x ^ 2 := by
  rw [harrisEnvelopingSquare, _root_.map_pow, envelopingAction_ι, smoothLie_tmul, one_smul]

theorem smoothHarrisSquareSum_eq :
    D.smoothHarrisSquareSum C X = ∑ i, D.smoothDerivative C (X i) ^ 2 := by
  rw [smoothHarrisSquareSum, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => D.envelopingAction_harrisEnvelopingSquare C (X i)

/-- Let `X` be a finite family of real Lie elements and `J` a subset of indices with
`X j` in the Lie algebra of the full archimedean stabilizer `K∞`, which contains the
positive real scalars. If the enveloping sum of all squares minus twice the `J`-sum
is central, the action of the full sum of squares has a monic polynomial annihilating
each `K∞`-finite and centre-finite smooth vector. -/
theorem exists_monic_aeval_smoothHarrisSquareSum
    (J : Finset (Fin m)) (hJ : ∀ j ∈ J, X j ∈ D.archimedeanCentralizerLie C)
    (hcenter : (∑ i, D.harrisEnvelopingSquare (X i) -
        (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (X j)) ∈
      Subalgebra.center ℂ D.EnvelopingAlgebra)
    (f : D.smoothFunctions) (hK : f ∈ D.archimedeanFiniteVectors C)
    (hZ : f ∈ D.centerFiniteVectors C) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval (D.smoothHarrisSquareSum C X) p f = 0 := by
  let W := orbitSpan (D.archimedeanTranslation C) f
  let : FiniteDimensional ℂ W := hK
  let ρZ := (D.centerAction C).toMonoidHom
  let P := (2 : ℂ) • ∑ j ∈ J, D.harrisEnvelopingSquare (X j)
  let T := D.envelopingAction C P
  let z : D.EnvelopingCenter := ⟨∑ i, D.harrisEnvelopingSquare (X i) - P, hcenter⟩
  have hWZ : W ≤ D.centerFiniteVectors C := by
    apply Submodule.span_le.mpr
    rintro u ⟨k, rfl⟩
    exact D.realTranslation_mem_centerFiniteVectors C k.1 hZ
  have hT (u : D.smoothFunctions) (hu : u ∈ W) : T u ∈ W := by
    have hT' : T u = (2 : ℂ) • ∑ j ∈ J, D.smoothDerivative C (X j)
        (D.smoothDerivative C (X j) u) := by
      simp only [T, P, _root_.map_smul, _root_.map_sum, envelopingAction_harrisEnvelopingSquare,
        LinearMap.smul_apply, LinearMap.sum_apply, pow_two, Module.End.mul_apply]
    rw [hT']
    apply W.smul_mem
    exact W.sum_mem fun j hj => smoothDerivative_mem_stabilizerOrbit D C f hK (X j) (hJ j hj) _
      (smoothDerivative_mem_stabilizerOrbit D C f hK (X j) (hJ j hj) u hu)
  obtain ⟨U, hUfin, hWU, hUZ, hUT⟩ :=
    exists_stable_finite ρZ W (fun u hu => hWZ hu) {T}
      (fun S hS => by simpa only [Set.mem_singleton_iff.mp hS] using hT)
      (fun S hS z' => by
        rw [Set.mem_singleton_iff.mp hS]
        change D.envelopingAction C P * D.envelopingAction C z'.val =
          D.envelopingAction C z'.val * D.envelopingAction C P
        rw [← _root_.map_mul, ← _root_.map_mul, (Subalgebra.mem_center_iff.mp z'.property) P])
  have hsum : D.smoothHarrisSquareSum C X = ρZ z + T := by
    change D.envelopingAction C (∑ i, D.harrisEnvelopingSquare (X i)) =
      D.envelopingAction C (∑ i, D.harrisEnvelopingSquare (X i) - P) + D.envelopingAction C P
    rw [← _root_.map_add, sub_add_cancel]
  let := hUfin
  apply exists_monic_aeval_eq_zero _ U _ f (hWU (self_mem_orbitSpan _ _))
  intro u hu
  rw [hsum, LinearMap.add_apply]
  exact U.add_mem (hUZ z u hu) (hUT T (Set.mem_singleton T) u hu)

end Langlands.Shimura.CentralSimpleUnitaryData
