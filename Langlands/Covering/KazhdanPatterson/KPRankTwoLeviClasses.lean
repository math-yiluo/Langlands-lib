import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer
import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralConjugation
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.BaseChange.InducedCharacterFormulaStatement

/-! # The two diagonal Levi classes in a regular split conjugacy class -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape BaseChange JacquetLanglands

variable {F : Type*} [Field F]

/-- The orderings of the two eigenvalues, starting with the original order. -/
def rankTwoOrder (j : Fin 2) : Equiv.Perm (Fin 2) :=
  if j = 0 then 1 else Equiv.swap 0 1

/-- Representatives for the diagonal Levi classes of a split regular element. -/
def rankTwoLeviClasses (d : Fin 2 → Fˣ) (j : Fin 2) : (singletons 2).Levi F :=
  singletonLevi F (d ∘ rankTwoOrder j)

/-- The conjugators are the original diagonalizer followed by a permutation matrix. -/
theorem rankTwoLeviClasses_conj (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ) (j : Fin 2) :
    let x := g⁻¹ * permutation 2 F (rankTwoOrder j)
    x⁻¹ * (g⁻¹ * diagonalUnits d * g) * x = (singletons 2).leviEmbedding F (rankTwoLeviClasses d j) := by
  dsimp only [rankTwoLeviClasses]
  rw [leviEmbedding_singletonLevi_eq_diagonalUnits, ← permutation_inv_mul_diagonalUnits_mul]
  group

private theorem singleton_surj (m : (singletons 2).Levi F) :
    ∃ b : Fin 2 → Fˣ, singletonLevi F b = m :=
  ⟨fun i => determinant (m i), funext fun i => RankinSelberg.scalar_determinant_rankOne (m i)⟩

private theorem rankTwo_perm_of_conj (b d : Fin 2 → Fˣ) (hd : Function.Injective d)
    (x : GeneralLinear 2 F) (hx : x⁻¹ * diagonalUnits d * x = diagonalUnits b) :
    ∃ j, d ∘ rankTwoOrder j = b := by
  have hb : Function.Injective b := by
    rw [← kp_isRegularSemisimple_diagonalUnits_iff, ← hx]
    exact isRegularSemisimple_conj ((kp_isRegularSemisimple_diagonalUnits_iff d).mpr hd) x
  have hpoly := BaseChange.charpoly_conj x (diagonalUnits d)
  rw [hx, diagonalUnits_val, diagonalUnits_val, Matrix.charpoly_diagonal,
    Matrix.charpoly_diagonal, Fin.prod_univ_two, Fin.prod_univ_two] at hpoly
  have he (i : Fin 2) : b i = d 0 ∨ b i = d 1 := by
    have hi := congrArg (Polynomial.eval (b i : F)) hpoly
    have hz : ((b i : F) - d 0) * ((b i : F) - d 1) = 0 := by
      fin_cases i <;> simpa using hi.symm
    exact (mul_eq_zero.mp hz).imp (fun h => Units.ext (sub_eq_zero.mp h))
      (fun h => Units.ext (sub_eq_zero.mp h))
  have hn := hb.ne (show (0 : Fin 2) ≠ 1 by decide)
  rcases he 0 with h0 | h0 <;> rcases he 1 with h1 | h1
  · exact (hn (h0.trans h1.symm)).elim
  · refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [rankTwoOrder, h0, h1]
  · refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> simp [rankTwoOrder, h0, h1]
  · exact (hn (h0.trans h1.symm)).elim

/-- The two orderings are distinct Levi classes and exhaust the ambient orbit in the Levi. -/
theorem rankTwo_isLeviClassSystem (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ)
    (hd : Function.Injective d) :
    IsLeviClassSystem (singletons 2) (g⁻¹ * diagonalUnits d * g) (rankTwoLeviClasses d) := by
  refine ⟨fun j => ⟨_, rankTwoLeviClasses_conj g d j⟩, ?_, ?_⟩
  · rintro j k ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := singleton_surj y
    unfold rankTwoLeviClasses at hy
    rw [← map_inv, ← map_mul, ← map_mul, mul_comm _ (d ∘ rankTwoOrder j),
      mul_assoc, inv_mul_cancel, mul_one] at hy
    have he := congrArg (fun m : (singletons 2).Levi F => determinant (m 0)) hy
    have hj (i : Fin 2) : rankTwoOrder i 0 = i := by fin_cases i <;> simp [rankTwoOrder]
    apply hd
    change determinant (scalar (d (rankTwoOrder j 0)) : GeneralLinear 1 F) =
      determinant (scalar (d (rankTwoOrder k 0)) : GeneralLinear 1 F) at he
    simpa only [hj, determinant, scalar, Matrix.GeneralLinearGroup.det_scalar,
      Fintype.card_fin, pow_one] using he
  · rintro m ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := singleton_surj m
    rw [leviEmbedding_singletonLevi_eq_diagonalUnits] at hx
    obtain ⟨j, hj⟩ := rankTwo_perm_of_conj b d hd (g * x) (by rw [← hx]; group)
    exact ⟨j, 1, by simp only [rankTwoLeviClasses, hj, inv_one, one_mul, mul_one]⟩

/-- The nonsplit class has the empty system for the diagonal Levi. -/
theorem rankTwo_isLeviClassSystem_empty (x : GeneralLinear 2 F)
    (hx : ¬∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g) :
    IsLeviClassSystem (singletons 2) x (Fin.elim0 : Fin 0 → (singletons 2).Levi F) := by
  refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
  rintro m ⟨g, hg⟩
  obtain ⟨b, rfl⟩ := singleton_surj m
  rw [leviEmbedding_singletonLevi_eq_diagonalUnits] at hg
  exact (hx ⟨g⁻¹, b, by rw [← hg]; group⟩).elim

/-- If a power is split and regular, the original element is split in the same basis
and the powers of its two entries are distinct. -/
theorem rankTwo_split_of_regular_power (x : GeneralLinear 2 F) (n : ℕ)
    (hr : IsRegularSemisimple (x ^ n)) (g : GeneralLinear 2 F) (a : Fin 2 → Fˣ)
    (he : x ^ n = g⁻¹ * diagonalUnits a * g) :
    ∃ d : Fin 2 → Fˣ, x = g⁻¹ * diagonalUnits d * g ∧ Function.Injective (d ^ n) := by
  have hdiag : g * x ^ n * g⁻¹ = diagonalUnits a := by rw [he]; group
  have ha : Function.Injective a := by
    rw [← kp_isRegularSemisimple_diagonalUnits_iff, ← hdiag]
    simpa only [inv_inv] using isRegularSemisimple_conj hr g⁻¹
  have hp : (g * x * g⁻¹) ^ n = diagonalUnits a := conj_pow.trans hdiag
  have hm : g * x * g⁻¹ ∈ glCentralizer (diagonalUnits a) := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff, ← hp]
    exact Commute.self_pow _ n
  rw [kp_glCentralizer_diagonalUnits _ ha] at hm
  obtain ⟨m, hm⟩ := hm
  obtain ⟨d, rfl⟩ := singleton_surj m
  rw [leviEmbedding_singletonLevi_eq_diagonalUnits] at hm
  refine ⟨d, by rw [hm]; group, ?_⟩
  rw [← kp_isRegularSemisimple_diagonalUnits_iff, map_pow, hm, hp,
    kp_isRegularSemisimple_diagonalUnits_iff]
  exact ha

section Weight

variable {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]

/-- Both relative discriminant weights cancel the same ambient Weyl factor. -/
theorem rankTwoLeviClasses_weight (g : GeneralLinear 2 L) (d : Fin 2 → Lˣ)
    (hd : Function.Injective d) (a : Fin 2 → ℂ) :
    (kpWeylDiscriminantFactor (g⁻¹ * diagonalUnits d * g) : ℂ) *
      (∑ j, relativeDiscriminantWeight (singletons 2) (rankTwoLeviClasses d j) * a j) = a 0 + a 1 := by
  have hp := kpWeylDiscriminantFactor_pos ((kp_isRegularSemisimple_diagonalUnits_iff d).mpr hd)
  have he (j : Fin 2) : relativeDiscriminantWeight (singletons 2) (rankTwoLeviClasses d j) =
      (kpWeylDiscriminantFactor (diagonalUnits d) : ℂ)⁻¹ := by
    rw [relativeDiscriminantWeight, rankTwoLeviClasses, ← kp_weylDiscriminant_diagonal,
      Complex.ofReal_inv]
    change (kpWeylDiscriminantFactor (diagonalUnits (d ∘ rankTwoOrder j)) : ℂ)⁻¹ = _
    rw [← permutation_inv_mul_diagonalUnits_mul, kpWeylDiscriminantFactor_conj]
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [kpWeylDiscriminantFactor_conj, Fin.sum_univ_two, he, he, mul_add,
    mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn]

end Weight

end Langlands.KazhdanPatterson
