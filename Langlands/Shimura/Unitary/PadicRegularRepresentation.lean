import Langlands.Algebra.MatrixProductRegularModule
import Langlands.Algebra.ProductFieldModuleRank
import Langlands.Shimura.Unitary.PadicMatrixCharts

/-!
# Regular representations of the completed Harris algebra
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality Langlands.Algebra

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]

local notation "v" => rationalPrimePlace p
local notation "Lw" w => adicCompletion K (Subtype.val w)

/-- The \(p\)-adic scalar extension of the center as a product of local fields. -/
def padicCenterChart : (ℚ_[p] ⊗[ℚ] K) ≃ₐ[ℚ_[p]] (∀ w : FinitePlacesAbove K v, Lw w) where
  toRingEquiv :=
    ((Algebra.TensorProduct.comm ℚ ℚ_[p] K).toRingEquiv.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[ℚ] K)
        (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩).toAlgEquiv).toRingEquiv).trans
      (PlaceTensor.fieldTensorEquiv v (K := K)).toRingEquiv
  commutes' x := by
    funext w
    change PlaceTensor.fieldTensorEquiv v
        ((1 : K) ⊗ₜ[ℚ] (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x)) w =
      FiniteExtension.completionMap v w.1 (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x)
    have h := PlaceTensor.fieldTensorEquiv_tmul v (1 : K)
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) w
    simpa only [map_one, mul_one] using h

theorem padicCenterChart_tmul (x : ℚ_[p]) (a : K) (w : FinitePlacesAbove K v) :
    padicCenterChart (x ⊗ₜ[ℚ] a) w =
      algebraMap ℚ_[p] (Lw w) x * algebraMap K (Lw w) a :=
  PlaceTensor.fieldTensorEquiv_tmul v a
    (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨p, Fact.out⟩ x) w

theorem completionFiniteDimensional (w : FinitePlacesAbove K v) : FiniteDimensional ℚ_[p] (Lw w) := by
  let : Module.Finite ℚ_[p] (∀ q : FinitePlacesAbove K v, Lw q) :=
    Module.Finite.equiv (padicCenterChart (K := K) (p := p)).toLinearEquiv
  exact Module.Finite.of_surjective
    (LinearMap.proj w : (∀ q : FinitePlacesAbove K v, Lw q) →ₗ[ℚ_[p]] Lw w)
    (Function.surjective_eval w)

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A] {n : ℕ}

theorem padicMatrixChart_scalar (φ : PlaceCharts K A v n) (a : K) :
    padicMatrixChart φ ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap K A a) =
      matrixProductCenter (k := ℚ_[p]) (I := Fin n) (padicCenterChart ((1 : ℚ_[p]) ⊗ₜ[ℚ] a)) := by
  funext w
  rw [padicMatrixChart_tmul]
  change φ w ((algebraMap ℚ_[p] (Lw w) 1) ⊗ₜ[K] algebraMap K A a) =
    algebraMap (Lw w) (Matrix (Fin n) (Fin n) (Lw w))
      (padicCenterChart ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) w)
  rw [padicCenterChart_tmul, map_one, one_mul, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
  exact (φ w).commutes (algebraMap K (Lw w) a)

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]

set_option maxHeartbeats 650000 in
/-- A completed representation of the prescribed dimension with rational center
trace is isomorphic to the left regular module. -/
def padicRegularRepresentationEquiv (φ : PlaceCharts K A v n) (i₀ : Fin n)
    (ρ : (ℚ_[p] ⊗[ℚ] A) →ₐ[ℚ_[p]] Module.End ℚ_[p] V)
    (t : K →ₗ[ℚ] ℚ)
    (ht : ∀ a : K, LinearMap.trace ℚ_[p] V (ρ ((1 : ℚ_[p]) ⊗ₜ[ℚ] algebraMap K A a)) =
      algebraMap ℚ ℚ_[p] (t a))
    (hd : finrank ℚ_[p] V = finrank ℚ K * n ^ 2) :
    {e : (ℚ_[p] ⊗[ℚ] A) ≃ₗ[ℚ_[p]] V // ∀ a x : ℚ_[p] ⊗[ℚ] A, e (a * x) = ρ a (e x)} := by
  classical
  let wchart := padicMatrixChart φ
  let ρ' := ρ.comp wchart.symm.toAlgHom
  letI : ∀ w : FinitePlacesAbove K v, FiniteDimensional ℚ_[p] (Lw w) :=
    completionFiniteDimensional
  letI : ∀ w : FinitePlacesAbove K v, CharZero (Lw w) := fun w =>
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (Lw w)).injective
  have htrace (a : K) :
      LinearMap.trace ℚ_[p] V
          ((ρ'.comp matrixProductCenter) (padicCenterChart ((1 : ℚ_[p]) ⊗ₜ[ℚ] a))) =
        algebraMap ℚ ℚ_[p] (t a) := by
    change LinearMap.trace ℚ_[p] V (ρ
      (wchart.symm (matrixProductCenter (k := ℚ_[p]) (I := Fin n)
        (padicCenterChart ((1 : ℚ_[p]) ⊗ₜ[ℚ] a))))) = _
    rw [← padicMatrixChart_scalar φ a]
    exact (congrArg (fun z : ℚ_[p] ⊗[ℚ] A => LinearMap.trace ℚ_[p] V (ρ z))
      (wchart.symm_apply_apply _)).trans (ht a)
  have h (w : FinitePlacesAbove K v) :
      productFieldSummandDim (ρ'.comp matrixProductCenter) w =
        finrank (Lw w) (Matrix (Fin n) (Fin n) (Lw w)) := by
    have hcenter (a : K) (q : FinitePlacesAbove K v) :
        padicCenterChart ((1 : ℚ_[p]) ⊗ₜ[ℚ] a) q = algebraMap K (Lw q) a := by
      rw [padicCenterChart_tmul, map_one, one_mul]
    have hdim := productFieldSummandDim_eq_of_rationalTrace padicCenterChart hcenter
      (ρ'.comp matrixProductCenter) t htrace (n ^ 2) hd w
    simpa only [finrank_matrix, Fintype.card_fin, finrank_self, mul_one, pow_two] using hdim
  let e := matrixProductRegularEquiv ρ' i₀ h
  refine ⟨wchart.toLinearEquiv.trans e.val, fun a x => ?_⟩
  change e.val (wchart (a * x)) = ρ a (e.val (wchart x))
  rw [map_mul, e.property]
  change ρ (wchart.symm (wchart a)) _ = _
  rw [AlgEquiv.symm_apply_apply]

end Langlands.Shimura.KottwitzUnramified.PadicCharts
