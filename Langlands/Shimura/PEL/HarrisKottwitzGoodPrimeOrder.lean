import Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeLattice
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Unramified.LocalRing

/-! # The unramified matrix algebra and maximal completed Harris order -/

noncomputable section

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Valued FiniteExtension WithZero

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000

local instance (q : Langlands.Global.FinitePlace ℚ) : Algebra ℚ (q.adicCompletion ℚ) :=
  instAlgebraAdicCompletion (𝓞 ℚ) ℚ q

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

local notation "q₀" => rationalPrimePlace p
local notation "Lw" w => adicCompletion F (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers F (Subtype.val w)
local notation "Qp" => ℚ_[p]
local notation "Zp" => ℤ_[p]

private theorem mem_completedIntegers_of_isIntegral (w : FinitePlacesAbove F q₀)
    {x : Lw w} (hx : IsIntegral Zp x) : x ∈ Ow w := by
  have h : IsIntegral (Ow w) x := hx.tower_top
  let ν : Valuation (Lw w) ℤᵐ⁰ := Valued.v
  exact (Valuation.integer.integers ν).mem_of_integral h

private theorem integralClosure_completedIntegers (w : FinitePlacesAbove F q₀) :
    IsIntegralClosure (Ow w) Zp (Lw w) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff := ⟨fun h => ⟨⟨_, mem_completedIntegers_of_isIntegral p w h⟩, rfl⟩,
    fun ⟨y, hy⟩ => hy ▸ (IsIntegral.of_finite Zp y).algebraMap⟩

private theorem completionIntegers_isUnramified (hunr : IsUnramifiedAt q₀ F)
    (w : FinitePlacesAbove F q₀) : Algebra.FormallyUnramified Zp (Ow w) := by
  let R := adicCompletionIntegers ℚ q₀
  let e := PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)
  let eRes : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField Zp :=
    IsLocalRing.ResidueField.mapEquiv e.toRingEquiv.symm
  let : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_injective (eRes.trans PadicInt.residueField) (eRes.trans PadicInt.residueField).injective
  let : PerfectField (IsLocalRing.ResidueField R) := PerfectField.ofFinite
  have hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R (Ow w)) =
      IsLocalRing.maximalIdeal (Ow w) := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hπv : Valued.v (π : adicCompletion ℚ q₀) = WithZero.exp (-1) := by
      have h := Valuation.isUniformizer_of_maximalIdeal_eq_span
        (v := (Valued.v : Valuation (adicCompletion ℚ q₀) ℤᵐ⁰)) hπ.maximalIdeal_eq
      exact h.trans (congrArg (fun a : ℤᵐ⁰ˣ => (a : ℤᵐ⁰))
        (Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
          ((q₀).valuedAdicCompletion_surjective ℚ)))
    let π' := FiniteExtension.completionIntegersMap q₀ w.1 π
    have hπ' : (Valued.v : Valuation (Lw w) ℤᵐ⁰).IsUniformizer π' := by
      change Valued.v (FiniteExtension.completionMap q₀ w.1 (π : adicCompletion ℚ q₀)) = _
      rw [Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (w.1.valuedAdicCompletion_surjective F), FiniteExtension.valuation_completionMap,
        hunr w, pow_one, hπv, Units.val_mk0]
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    exact hπ'.is_generator.symm
  let : Finite (IsLocalRing.ResidueField (Ow w)) :=
    Finite.of_equiv _ (CompletionResidue.adicResidueEquiv F w.1).toEquiv
  let : Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField (Ow w)) :=
    Module.Finite.of_finite
  let : Algebra.IsSeparable (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField (Ow w)) :=
    ⟨fun x => PerfectField.separable_of_irreducible
      (minpoly.irreducible (IsIntegral.of_finite (IsLocalRing.ResidueField R) x))⟩
  let : Module.Finite R (Ow w) := IntegralTopology.localFinite q₀ w
  let : Algebra.EssFiniteType R (Ow w) := Algebra.EssFiniteType.of_finiteType R (Ow w)
  have h : Algebra.FormallyUnramified R (Ow w) :=
    Algebra.FormallyUnramified.of_map_maximalIdeal (R := R) (S := Ow w) hmap
  have h₁ := RingHom.FormallyUnramified.of_surjective
    (f := e.toRingEquiv.toRingHom) e.surjective
  have h₂ : (FiniteExtension.completionIntegersMap q₀ w.1).FormallyUnramified :=
    RingHom.formallyUnramified_algebraMap.2 h
  exact RingHom.formallyUnramified_algebraMap.1 (h₁.comp h₂)

private theorem completedField_isUnramified (hunr : IsUnramifiedAt q₀ F)
    (w : FinitePlacesAbove F q₀) : IsUnramifiedPadicExtension p (Lw w) := by
  refine ⟨?_, ?_⟩
  · have h : (FiniteExtension.completionMap q₀ w.1).Finite :=
      RingHom.finite_algebraMap.2 (FiniteExtension.local_finite q₀ w.1)
    change Module.Finite Qp (Lw w)
    rw [← RingHom.finite_algebraMap]
    exact h.comp (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).toRingEquiv.finite
  · let : IsIntegralClosure (Ow w) Zp (Lw w) := integralClosure_completedIntegers p w
    let : Algebra.FormallyUnramified Zp (Ow w) := completionIntegers_isUnramified p hunr w
    exact Algebra.FormallyUnramified.of_equiv
      (IsIntegralClosure.equiv Zp (Ow w) (Lw w) (integralClosure Zp (Lw w)))

variable {A : Type} [Ring A] [Algebra ℚ A] [Algebra F A] [IsScalarTower ℚ F A] {n : ℕ}

/-- At an unramified place the matrix chart exhibits the rational
algebra as a product of matrices over unramified \(p\)-adic fields. -/
theorem isUnramifiedMatrixProductAt_of_chart (φ : PlaceCharts F A q₀ n)
    (hunr : IsUnramifiedAt q₀ F) : IsUnramifiedMatrixProductAt p A := by
  classical
  exact ⟨FinitePlacesAbove F q₀, inferInstance, fun w => Lw w, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => n, completedField_isUnramified p hunr, ⟨padicMatrixChart φ⟩⟩

/-- Any finite algebra containing the product matrix order is contained in it.
Matrix units isolate an entry in a diagonal corner, where integrality of
the matrix gives integrality of the entry. -/
theorem integralMatrixOrder_maximal (S : Subalgebra Zp (MatrixProduct F q₀ n))
    (hS : integralMatrixOrder p F n ≤ S) (hfg : S.toSubmodule.FG) :
    S ≤ integralMatrixOrder p F n := by
  intro X hX
  rw [mem_integralMatrixOrder]
  intro w i j
  let ei : MatrixProduct F q₀ n := fun _ => Matrix.single i i 1
  let eji : MatrixProduct F q₀ n := fun _ => Matrix.single j i 1
  have single_mem (a b : Fin n) : (fun _ => Matrix.single a b 1) ∈ integralMatrixOrder p F n := by
    apply (mem_integralMatrixOrder _).2
    intro w' i' j'
    by_cases h₁ : a = i' <;> by_cases h₂ : b = j' <;> simp [Matrix.single, h₁, h₂]
  have hY : ei * X * eji ∈ S := S.mul_mem (S.mul_mem (hS (single_mem i i)) hX)
    (hS (single_mem j i))
  have h := IsIntegral.of_mem_of_fg S hfg (ei * X * eji) hY
  have hw := h.map (Pi.evalAlgHom Zp (fun w : FinitePlacesAbove F q₀ =>
    Matrix (Fin n) (Fin n) (Lw w)) w)
  change IsIntegral Zp (Matrix.single i i 1 * X w * Matrix.single j i 1) at hw
  rw [Matrix.single_mul_mul_single, one_mul, mul_one, ← Matrix.diagonal_single] at hw
  let diag : (Fin n → Lw w) →ₐ[Zp] Matrix (Fin n) (Fin n) (Lw w) :=
    Matrix.diagonalAlgHom Zp
  change IsIntegral Zp (diag (Pi.single i (X w i j))) at hw
  have hs : IsIntegral Zp (Pi.single i (X w i j)) :=
    (isIntegral_algHom_iff diag Matrix.diagonal_injective).1 hw
  apply mem_completedIntegers_of_isIntegral p w
  simpa only [Pi.evalAlgHom_apply, Pi.single_eq_same] using
    hs.map (Pi.evalAlgHom Zp (fun _ : Fin n => Lw w) i)

end Langlands.Shimura.KottwitzUnramified.PadicCharts
