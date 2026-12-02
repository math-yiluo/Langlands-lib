import Langlands.Shimura.Unitary.KottwitzCompletionConjugation
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic

/-! # Unit norms at a conjugation-fixed finite place -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField WithZero Valued Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme.SU3Root

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : HeightOneSpectrum (𝓞 ℚ)}
  (q : FinitePlacesAbove K p) (e : placeConj (E := E) p q = q)

local notation "L" => adicCompletion K (Subtype.val q)
local notation "O" => adicCompletionIntegers K (Subtype.val q)
local notation "c" => completedConjTo q q e

omit [NumberField E] in
theorem fixedPlaceConj_involutive : Function.Involutive c :=
  completedConjTo_comp q q q e e rfl

omit [NumberField E] in
theorem exists_fixedPlaceConj_ne : ∃ a : L, c a ≠ a := by
  obtain ⟨x, hx⟩ : ∃ x : K, cmConjugation E K x ≠ x := by
    by_contra! h
    exact cmConjugation_ne_one E K (AlgEquiv.ext h)
  refine ⟨algebraMap K L x, fun h => hx ((algebraMap K L).injective ?_)⟩
  rw [completedConjTo_algebraMap] at h
  exact h

omit [NumberField E] in
/-- The involution on the valuation ring induced by conjugation at its fixed place. -/
@[instance_reducible]
def fixedPlaceStar : StarRing O where
  star x := ⟨c x, (completedConjTo_integral q q e x).mpr x.property⟩
  star_involutive x := Subtype.ext (fixedPlaceConj_involutive q e x)
  star_mul x y := Subtype.ext ((map_mul c (x : L) (y : L)).trans (mul_comm _ _))
  star_add x y := Subtype.ext (map_add c (x : L) (y : L))

omit [NumberField E] [IsTotallyComplex K] in
theorem isUnit_two_of_integral_inv
    (h₂ : algebraMap K L ((2 : K)⁻¹) ∈ O) : IsUnit (2 : O) := by
  let t : O := ⟨algebraMap K L ((2 : K)⁻¹), h₂⟩
  have ht : (2 : O) * t = 1 := by
    apply Subtype.ext
    change (2 : L) * algebraMap K L ((2 : K)⁻¹) = 1
    rw [← map_ofNat (algebraMap K L) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  exact isUnit_iff_exists_inv.mpr ⟨t, ht⟩

variable (v : HeightOneSpectrum (𝓞 E)) [hqv : q.1.asIdeal.LiesOver v.asIdeal]

local notation "F" => adicCompletion E v

private def fixedPlaceAlgebraConj : L ≃ₐ[F] L :=
  { c with
    commutes' := completedConjTo_completionMap v q q e (cmConjugation E K).commutes }

include e in
private theorem fixedPlace_finrank : Module.finrank F L = 2 := by
  classical
  have hdvd := localDegree_dvd v q.1
  rw [Algebra.IsQuadraticExtension.finrank_eq_two E K] at hdvd
  have hpos : 0 < Module.finrank F L := Module.finrank_pos
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have hne : Module.finrank F L ≠ 1 := by
    intro h
    obtain ⟨a, ha⟩ := exists_fixedPlaceConj_ne q e
    obtain ⟨x, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 a
    exact ha ((fixedPlaceAlgebraConj q e v).commutes x)
  omega

omit [IsTotallyReal E] [IsTotallyComplex K] [Algebra.IsQuadraticExtension E K]
  [q.1.asIdeal.LiesOver v.asIdeal] in
/-- At an unramified rational place the ramification index in the upper completion
over the real subfield is one. -/
theorem ramificationIdx_under_eq_one (h : q.1.asIdeal.ramificationIdx (𝓞 ℚ) = 1) :
    q.1.asIdeal.ramificationIdx (𝓞 E) = 1 := by
  let v := q.1.under (𝓞 E)
  have : q.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  rw [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) v.asIdeal q.1.asIdeal] at h
  exact Nat.eq_one_of_dvd_one ⟨v.asIdeal.ramificationIdx (𝓞 ℚ), by rw [mul_comm, h]⟩

include hqv in
/-- Every fixed unit in the valuation ring at an unramified, conjugation-fixed
place is the norm of a unit. -/
theorem exists_fixedPlace_unit_norm (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    {z : L} (hz : c z = z) (hval : (Valued.v z : ℤᵐ⁰) = 1) :
    ∃ b : L, (Valued.v b : ℤᵐ⁰) = 1 ∧ c b * b = z := by
  classical
  have : Algebra.IsQuadraticExtension F L := ⟨fixedPlace_finrank q e v⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.IsSeparable F L := inferInstance
  let s := fixedPlaceAlgebraConj q e v
  have hs : s = conjugation F L := conjugation_unique F L s (by
    obtain ⟨a, ha⟩ := exists_fixedPlaceConj_ne q e
    exact fun h => ha (congrArg (fun t : L ≃ₐ[F] L => t a) h))
  let x : F := Algebra.trace F L z / 2
  have hx : algebraMap F L x = z := by
    dsimp only [x]
    rw [map_div₀, map_ofNat, algebraMap_trace, ← hs]
    change (z + c z) / 2 = z
    rw [hz, ← two_mul, mul_comm, mul_div_cancel_right₀ _ two_ne_zero]
  have hv : (Valued.v x : ℤᵐ⁰) = 1 := by
    have h := hval
    rw [← hx] at h
    change Valued.v (FiniteExtension.completionMap v q.1 x) = 1 at h
    rwa [FiniteExtension.valuation_completionMap, he, pow_one] at h
  have hx0 : x ≠ 0 := fun h => one_ne_zero (hv.symm.trans (by rw [h, map_zero]))
  obtain ⟨b, hb, hnorm⟩ := FiniteExtension.exists_localNorm_eq_of_ramificationIdx_eq_one
    v q.1 he (Units.mk0 x hx0) hv
  refine ⟨b, hb, ?_⟩
  have h := Algebra.norm_eq_prod_automorphisms F (b : L)
  rw [quadratic_aut_univ F L, Finset.prod_insert, Finset.prod_singleton] at h
  · change Algebra.norm F (b : L) = x at hnorm
    rw [← hx, ← hnorm]
    rw [← hs] at h
    change algebraMap F L (Algebra.norm F (b : L)) = (b : L) * c (b : L) at h
    rw [mul_comm]
    exact h.symm
  · exact fun hmem => conjugation_ne_one F L ((Finset.mem_singleton.mp hmem).symm)

include hqv in
/-- Unit norms normalize every invariant diagonal unit of the integral Hermitian form. -/
theorem fixedPlace_unit_normalization (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) :
    letI := fixedPlaceStar q e
    ∀ a : Oˣ, star (a : O) = a → ∃ u : Oˣ, star (u : O) * (a : O) * u = 1 := by
  let := fixedPlaceStar q e
  intro a ha
  let aL := Units.map ((adicCompletionIntegers K q.1).toSubring.subtype.toMonoidHom) a
  let z : L := ↑aL⁻¹
  have ha' : c (↑(a : O) : L) = (↑(a : O) : L) := congrArg Subtype.val ha
  have hz : c z = z := by
    change c (↑aL⁻¹ : L) = ↑aL⁻¹
    rw [Units.val_inv_eq_inv_val]
    change c (↑(a : O) : L)⁻¹ = (↑(a : O) : L)⁻¹
    rw [map_inv₀, ha']
  have hv : (Valued.v z : ℤᵐ⁰) = 1 :=
    adicCompletionIntegers.isUnit_iff_valued_eq_one.mp a⁻¹.isUnit
  obtain ⟨b, hb, hnorm⟩ := exists_fixedPlace_unit_norm q e v he hz hv
  let b₀ : O := ⟨b, (mem_adicCompletionIntegers (𝓞 K) K q.1).mpr hb.le⟩
  obtain ⟨u, hu⟩ := (adicCompletionIntegers.isUnit_iff_valued_eq_one (a := b₀)).mpr hb
  refine ⟨u, ?_⟩
  have hnorm' : star (u : O) * (u : O) = (↑a⁻¹ : O) := by
    rw [hu]
    exact Subtype.ext hnorm
  rw [mul_right_comm, hnorm', Units.inv_mul]

end Langlands.Shimura.KottwitzUnramified
