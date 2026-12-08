import Langlands.Shimura.Unitary.IntegralHermitianTraceCongruence
import Langlands.Shimura.Unitary.UnramifiedUnitTrace

/-!
# Normalization of integral units for a Hermitian adjoint
-/

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Matrix

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality

section LocalRing

variable {R : Type*} [CommRing R] [StarRing R] [IsLocalRing R] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) R

private theorem exists_star_mul_mul_eq_one
    (htrace : ∃ b : R, IsUnit (b + star b))
    (hnorm : ∀ a : Rˣ, star (a : R) = a → ∃ u : Rˣ, star (u : R) * (a : R) * u = 1)
    (B : Mˣ) (hB : star B = B) : ∃ u : Mˣ, star u * B * u = 1 := by
  have hB' : (B : M)ᴴ = B := congrArg (fun u : Mˣ => (u : M)) hB
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
    UnitTrace.exists_integral_orthonormal_basis_of_unit_trace htrace hnorm
      (n := n) (B : M) hB' B.isUnit
  exact ⟨u, Units.ext hu⟩

/-- Every self-adjoint unit for a unimodular Hermitian adjoint can be normalized by
an integral congruence when the coefficient ring has unit trace and unit norms. -/
theorem exists_integralAdjointNormalizer
    (htrace : ∃ b : R, IsUnit (b + star b))
    (hnorm : ∀ a : Rˣ, star (a : R) = a → ∃ u : Rˣ, star (u : R) * (a : R) * u = 1)
    (H s : Mˣ) (hH : star H = H) (hs : H⁻¹ * star s * H = s) :
    ∃ g : Mˣ, g * s * (H⁻¹ * star g * H) = 1 := by
  let B := H * s
  have hB : star B = B := calc
    _ = star s * H := by rw [star_mul, hH]
    _ = H * (H⁻¹ * star s * H) := by group
    _ = B := congrArg (H * ·) hs
  obtain ⟨U, hU⟩ := exists_star_mul_mul_eq_one htrace hnorm B hB
  obtain ⟨V, hV⟩ := exists_star_mul_mul_eq_one htrace hnorm H hH
  let u := U * V⁻¹
  have hu : star u * B * u = H := calc
    _ = star (V⁻¹) * (star U * B * U) * V⁻¹ := by simp only [u, star_mul, mul_assoc]
    _ = star (V⁻¹) * (star V * H * V) * V⁻¹ := by rw [hU, hV]
    _ = H := by rw [star_inv]; group
  let g := H⁻¹ * star u * H
  have hg : H⁻¹ * star g * H = u := by
    simp only [g, star_mul, star_star, star_inv, hH]
    group
  refine ⟨g, ?_⟩
  calc
    _ = H⁻¹ * (star u * B * u) := by rw [hg]; simp only [g, B, mul_assoc]
    _ = 1 := by rw [hu, inv_mul_cancel]

end LocalRing

section FixedPlace

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
  [Algebra.IsQuadraticExtension E K] {p : HeightOneSpectrum (𝓞 ℚ)}
  (q : FinitePlacesAbove K p) (e : placeConj (E := E) p q = q) {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) (adicCompletionIntegers K (Subtype.val q))

/-- Choose the normalizing unit for a unimodular Hermitian adjoint at an unramified
fixed place, including the dyadic case. -/
noncomputable def fixedPlaceAdjointNormalizer (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    (H s : Mˣ) (hH : letI := fixedPlaceStar q e; star H = H)
    (hs : letI := fixedPlaceStar q e; H⁻¹ * star s * H = s) :
    letI := fixedPlaceStar q e
    {g : Mˣ // g * s * (H⁻¹ * star g * H) = 1} := by
  letI := fixedPlaceStar q e
  let v := q.1.under (𝓞 E)
  letI : q.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  exact Classical.indefiniteDescription _
    (exists_integralAdjointNormalizer (exists_fixedPlace_unit_trace q e he)
      (fixedPlace_unit_normalization q e v he) H s hH hs)

end FixedPlace

end Langlands.Shimura.KottwitzUnramified
