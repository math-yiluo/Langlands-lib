import Langlands.Algebra.NumberFieldBrauerFiniteSupport
import Langlands.Algebra.SplitOrderIntegralChart
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.SimpleRing.Congr

/-! # Integral split charts at almost all finite places -/

noncomputable section

open IsDedekindDomain Filter Module
open scoped NumberField TensorProduct

set_option autoImplicit false

universe v w

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.CentralSimple

variable {K : Type v} {A : Type w} [Field K] [NumberField K]
  [Ring A] [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- A central simple algebra of degree `n` splits at almost every finite place.
Shrinking its carrier to the universe of its center lets us use the Brauer group there. -/
theorem eventually_splitCharts {n : ℕ} (hn : finrank K A = n * n) :
    ∀ᶠ q : HeightOneSpectrum (𝓞 K) in cofinite,
      Nonempty ((q.adicCompletion K ⊗[K] A) ≃ₐ[q.adicCompletion K]
        Matrix (Fin n) (Fin n) (q.adicCompletion K)) := by
  let b := Module.finBasis K A
  let : Small.{v} A := small_of_injective b.equivFun.injective
  let e : A ≃ₐ[K] Shrink.{v} A := (Shrink.algEquiv K A).symm
  let : Algebra.IsCentral K (Shrink.{v} A) := ⟨fun z hz => by
    have h : e.symm z ∈ Subalgebra.center K A :=
      (MulEquivClass.apply_mem_center_iff e.symm).mpr hz
    obtain ⟨k, hk⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out (K := K) (D := A) h)
    exact Algebra.mem_bot.mpr ⟨k, by rw [← e.commutes, hk, e.apply_symm_apply]⟩⟩
  let : IsSimpleRing (Shrink.{v} A) := IsSimpleRing.of_ringEquiv e.toRingEquiv inferInstance
  let : FiniteDimensional K (Shrink.{v} A) := e.toLinearEquiv.finiteDimensional
  let B : CSA.{v, v} K := { toAlgCat := AlgCat.of K (Shrink.{v} A) }
  have h := Filter.eventually_cofinite.mpr (Brauer.finite_nonsplitFinitePlaces B)
  refine h.mono fun q hq => ?_
  obtain ⟨d, _, ⟨f⟩⟩ := hq
  let L := q.adicCompletion K
  let f' : L ⊗[K] A ≃ₐ[L] Matrix (Fin d) (Fin d) L :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) e).trans f
  have hd : n * n = d * d := hn.symm.trans (finrank_eq_matrix_size K A L d f')
  have hdn : d = n := by nlinarith
  subst d
  exact ⟨f'⟩

/-- A number field element is integral at almost all finite places. -/
theorem eventually_integralCoefficients (x : K) :
    ∀ᶠ q : HeightOneSpectrum (𝓞 K) in cofinite,
      algebraMap K (q.adicCompletion K) x ∈ q.adicCompletionIntegers K :=
  FiniteAdeleRing.cofinite_mem_adicCompletionIntegers (algebraMap K (FiniteAdeleRing (𝓞 K) K) x)

/-- The lattice of a basis at a completed place, expressed by its coordinates. -/
def HasIntegralCoordinates {ι : Type*} (b : Basis ι K A) (q : HeightOneSpectrum (𝓞 K))
    (x : q.adicCompletion K ⊗[K] A) : Prop :=
  ∀ i, (b.baseChange (q.adicCompletion K)).repr x i ∈ q.adicCompletionIntegers K

set_option maxHeartbeats 600000 in
/-- For almost every place the split chart can identify the basis lattice
with the full integral matrix order. -/
theorem eventually_integralSplitCharts {ι : Type*} [Fintype ι] (b : Basis ι K A)
    {n : ℕ} (hn : finrank K A = n * n) :
    ∀ᶠ q : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ e : (q.adicCompletion K ⊗[K] A) ≃ₐ[q.adicCompletion K] Matrix (Fin n) (Fin n) (q.adicCompletion K),
        ∀ x, e x ∈ (q.adicCompletionIntegers K).toSubring.matrix ↔ HasIntegralCoordinates b q x := by
  classical
  have hmul := eventually_all.2 fun i : ι => eventually_all.2 fun j : ι =>
    eventually_all.2 fun k : ι => eventually_integralCoefficients (b.repr (b i * b j) k)
  have hdual := eventually_all.2 fun i : ι => eventually_all.2 fun k : ι =>
    eventually_integralCoefficients (b.repr (regularTraceDualBasis b i) k)
  filter_upwards [eventually_splitCharts hn, hmul, hdual] with q ⟨e⟩ h₁ h₂
  let : IsFractionRing (q.adicCompletionIntegers K).toSubring (q.adicCompletion K) :=
    (HeightOneSpectrum.adicCompletionIntegers.integers K q).isFractionRing
  let : IsPrincipalIdealRing (q.adicCompletionIntegers K).toSubring :=
    inferInstanceAs (IsPrincipalIdealRing (q.adicCompletionIntegers K))
  exact ⟨integralSplitChart b (q.adicCompletionIntegers K).toSubring e,
    integralSplitChart_mem_iff b (q.adicCompletionIntegers K).toSubring e h₁ h₂⟩

end Langlands.Shimura.KottwitzUnramified
