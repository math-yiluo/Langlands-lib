import Langlands.Group.GL.CartanProof
import Mathlib.Tactic.NoncommRing
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Blocks
import Langlands.Group.GL.MatrixCongruenceNeighborhoodBasisProof
import Langlands.Representation.Conductor.JacquetScaledLevel

/-!
# Principal congruence subgroups and threshold factorizations
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear.Iwasawa Matrix

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {n : ℕ} (v : Valuation F Γ) (π : Fˣ)

def Level (r : ℤ) (A : Matrix (Fin n) (Fin n) F) : Prop := ∀ i j, v (A i j) ≤ v (π : F) ^ r

def At (r : ℤ) (g : GeneralLinear n F) : Prop := Level v π r (g.val - 1)

variable {v π} {r s : ℤ} {A B : Matrix (Fin n) (Fin n) F}

lemma Level.weaken (h : Level v π r A) (hp : v (π : F) < 1) (hs : s ≤ r) :
    Level v π s A := fun i j => (h i j).trans
      ((zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos v π) hp).2 hs)

lemma Level.add (h : Level v π r A) (k : Level v π r B) : Level v π r (A+B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (v.map_add _ _).trans (max_le (h i j) (k i j))

lemma Level.sub (h : Level v π r A) (k : Level v π r B) : Level v π r (A-B) := by
  intro i j
  rw [Matrix.sub_apply, sub_eq_add_neg]
  apply (v.map_add _ _).trans
  rw [v.map_neg]
  exact max_le (h i j) (k i j)

lemma Level.mul (h : Level v π r A) (k : Level v π s B) : Level v π (r+s) (A*B) := by
  intro i j
  rw [Matrix.mul_apply, zpow_add₀ (valuation_pos v π).ne']
  apply Valuation.map_sum_le v
  intro t _
  rw [map_mul]
  exact mul_le_mul' (h i t) (k t j)

lemma Level.one : Level v π 0 (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j
  rw [Matrix.one_apply, zpow_zero]
  split <;> simp

lemma At.integral {g : GeneralLinear n F} (h : At v π r g) (hp : v (π : F) < 1)
    (hr : 0 ≤ r) : Level v π 0 g.val := by
  have he := Level.add (Level.weaken h hp hr) Level.one
  rwa [sub_add_cancel] at he

lemma Level.torus (a : Fin n → ℤ) :
    Level v π r ((torus π a)⁻¹.val * A * (torus π a).val) ↔
    ∀ i j, v (A i j) ≤ v (π : F) ^ (r + a i - a j) := by
  apply forall_congr' fun i => forall_congr' fun j => ?_
  rw [torus_val, torus_inv_val, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    map_mul, map_mul, map_inv₀, map_zpow₀, map_zpow₀]
  have hp := valuation_pos v π
  rw [mul_comm (v (π : F) ^ a i)⁻¹,
    ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_iff₀ (zpow_pos hp _),
    ← zpow_add₀ hp.ne', zpow_sub₀ hp.ne', le_div_iff₀ (zpow_pos hp _)]

lemma at_torus {g : GeneralLinear n F} (a : Fin n → ℤ) :
    At v π r ((torus π a)⁻¹ * g * torus π a) ↔
    ∀ i j, v ((g.val - 1) i j) ≤ v (π : F) ^ (r + a i - a j) := by
  rw [← Level.torus a, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
  rfl

lemma commutator_level {g h : GeneralLinear n F} (hg : At v π r g) (hh : At v π s h)
    (hgi : Level v π 0 (g⁻¹).val) (hhi : Level v π 0 (h⁻¹).val) :
    At v π (r+s) (g * h * g⁻¹ * h⁻¹) := by
  have he := Level.mul hg hh
  have he' := Level.mul hh hg
  rw [add_comm s] at he'
  have hsub := he.sub he'
  rw [show (g.val - 1) * (h.val - 1) - (h.val - 1) * (g.val - 1) =
      g.val * h.val - h.val * g.val by noncomm_ring] at hsub
  have hres := (hsub.mul hgi).mul hhi
  rw [add_zero, add_zero, sub_mul, sub_mul, mul_assoc h.val, Units.mul_inv, mul_one,
    Units.mul_inv] at hres
  exact hres

/-- Crossing a single threshold in a relative diagonal position gives an
intermediate congruence subgroup contained in the product of the two end groups.
A gap allows the subgroup at the second endpoint to have greater depth. -/
theorem threshold_factorization (hp : v (π : F) < 1) (hr : 2 ≤ r)
    (a b : Fin n → ℤ) (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hab : ∀ i j, a i < a j → s + b i - b j ≤ r-1)
    {g : GeneralLinear n F} (hg : At v π r ((torus π a)⁻¹ * g * torus π a)) :
    ∃ x y : GeneralLinear n F, At v π r x ∧ At v π s ((torus π b)⁻¹ * y * torus π b) ∧
      g = x * y := by
  rw [at_torus] at hg
  let D := g.val - 1
  let N := Matrix.of fun i j => if a i < a j then D i j else 0
  have hn : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro t _
    simp only [N, Matrix.of_apply]
    have := ha i
    have := ha t
    have := ha j
    split_ifs <;> first | omega | simp
  let y : GeneralLinear n F := ⟨1 + N, 1 - N, by noncomm_ring [hn], by noncomm_ring [hn]⟩
  have he (i j : Fin n) : v (D i j) ≤ v (π : F) ^ (r - 1) := by
    refine (hg i j).trans ((zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos v π) hp).2 ?_)
    have := ha i
    have := ha j
    omega
  have hD : Level v π (r - 1) D := he
  have hN : Level v π (r - 1) N := by
    intro i j
    simp only [N, Matrix.of_apply]
    split
    · exact he i j
    · simp
  have hDN : Level v π r (D - N) := by
    intro i j
    simp only [N, Matrix.of_apply, Matrix.sub_apply]
    split
    · simp
    · rw [sub_zero]
      exact (hg i j).trans ((zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos v π) hp).2 (by omega))
  refine ⟨g * y⁻¹, y, ?_, ?_, by group⟩
  · change Level v π r (g.val * (1 - N) - 1)
    rw [show g.val * (1 - N) - 1 = D - N - D*N by unfold D; noncomm_ring]
    exact hDN.sub ((hD.mul hN).weaken hp (by omega))
  · rw [at_torus, show y.val = 1 + N from rfl, add_sub_cancel_left]
    intro i j
    simp only [N, Matrix.of_apply]
    split
    · rename_i hij
      exact (he i j).trans
        ((zpow_le_zpow_iff_right_of_lt_one₀ (valuation_pos v π) hp).2 (hab i j hij))
    · simp

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa HarishChandraSchwartz ValuativeRel Topology

variable {F : Type} [Field F] [ValuativeRel F] {π : Fˣ}
  (hp : IsUniformizingElement (valuation F) π)

include hp in
theorem level_iff (r : ℕ) (x : F) :
    (∃ z : (valuation F).integer, z ∈ IsLocalRing.maximalIdeal (valuation F).integer ^ r ∧
      (z : F) = x) ↔ valuation F x ≤ valuation F (π : F) ^ (r : ℤ) := by
  have he (z : (valuation F).integer) :
      z ∈ IsLocalRing.maximalIdeal (valuation F).integer ^ r ↔
        valuation F (z : F) ≤ valuation F (π : F) ^ (r : ℤ) := by
    rw [Conductor.maximalIdeal_pow_eq_span_jacquetUniformizer _ π hp,
      Ideal.mem_span_singleton, (Valuation.integer.integers (valuation F)).dvd_iff_le,
      zpow_natCast, ← map_pow]
    rfl
  simp_rw [he]
  constructor
  · rintro ⟨z, h, rfl⟩
    exact h
  intro h
  have hx : x ∈ (valuation F).integer := by
    rw [Valuation.mem_integer_iff]
    exact h.trans (by rw [zpow_natCast]; exact pow_le_one₀ zero_le hp.1.le)
  exact ⟨⟨x, hx⟩, h, rfl⟩

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}

include hp in
theorem principal_spec (n : ℕ) (r : ℕ+) : ∃ U : CompactOpenSubgroup (GeneralLinear n F),
    ∀ g, g ∈ U.1 ↔ At (valuation F) π (r : ℕ) g := by
  obtain ⟨H, hh, hc, ho⟩ := (matrixCongruenceNeighborhoodBasis F n).1 r
  rw [← hh] at hc ho
  refine ⟨⟨⟨H, ho⟩, hc⟩, ?_⟩
  intro g
  change g ∈ (H : Set _) ↔ _
  rw [hh]
  simp only [Set.mem_ofPred_eq, level_iff hp, At, Level, Matrix.sub_apply]

/-- Principal subgroup at a strictly positive level. -/
def principal (n : ℕ) (r : ℕ+) : CompactOpenSubgroup (GeneralLinear n F) :=
  (principal_spec hp n r).choose

lemma mem_principal (r : ℕ+) {g : GeneralLinear n F} :
    g ∈ (principal hp n r).1 ↔ At (valuation F) π (r : ℕ) g :=
  (principal_spec hp n r).choose_spec g

lemma principal_mono {r s : ℕ+} (h : r ≤ s) : (principal hp n s).1 ≤ (principal hp n r).1 := by
  intro g hg
  exact (mem_principal hp r).2 (Level.weaken ((mem_principal hp s).1 hg) hp.1
    (Int.ofNat_le.mpr h))

lemma principal_basis (n : ℕ) : (𝓝 (1 : GeneralLinear n F)).HasBasis (fun _ : ℕ+ => True)
    (fun r => ((principal hp n r).1 : Set (GeneralLinear n F))) := by
  convert (matrixCongruenceNeighborhoodBasis F n).2 using 1
  ext r g
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_principal, level_iff hp, At, Level,
    Matrix.sub_apply]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma level_zero_integral {g : GeneralLinear n F} (hg : g ∈ integralRange (valuation F) n) :
    Level (valuation F) π 0 g.val := by
  intro i j
  rw [zpow_zero]
  exact (Valuation.mem_integer_iff _ _).mp (Cartan.entry_mem_of_mem hg i j)

lemma principal_integral_conj (r : ℕ+) {g : GeneralLinear n F}
    (hg : g ∈ integralRange (valuation F) n) : (principal hp n r).conj g = principal hp n r := by
  have hw {t : GeneralLinear n F} (ht : t ∈ integralRange (valuation F) n)
      (x : GeneralLinear n F) (hx : x ∈ (principal hp n r).1) :
      t⁻¹ * x * t ∈ (principal hp n r).1 := by
    rw [mem_principal] at hx ⊢
    have he := ((level_zero_integral ((integralRange (valuation F) n).inv_mem ht)).mul hx).mul
      (level_zero_integral ht)
    rw [zero_add, add_zero, mul_sub, sub_mul, mul_one, Units.inv_mul] at he
    exact he
  apply Subtype.ext
  ext x
  rw [CompactOpenSubgroup.mem_conj]
  refine ⟨fun h => ?_, hw hg x⟩
  simpa [mul_assoc]
    using hw ((integralRange (valuation F) n).inv_mem hg) _ h

/-- The subgroups between the indicated consecutive levels normalize one another. -/
theorem principal_normalize {r s : ℕ+} (hrs : (s : ℤ) ≤ 2 * (r : ℤ))
    {W : CompactOpenSubgroup (GeneralLinear n F)}
    (hlo : (principal hp n s).1 ≤ W.1) (hhi : W.1 ≤ (principal hp n r).1)
    {g : GeneralLinear n F} (hg : g ∈ (principal hp n r).1) : W.conj g = W := by
  have hw {x : GeneralLinear n F} (hx : x ∈ (principal hp n r).1) {y : GeneralLinear n F}
      (hy : y ∈ W.1) : x * y * x⁻¹ ∈ W.1 := by
    have hi {z : GeneralLinear n F} (hz : z ∈ (principal hp n r).1) :
        Level (valuation F) π 0 (z⁻¹).val :=
      At.integral ((mem_principal hp r).1 ((principal hp n r).1.inv_mem hz)) hp.1 (by omega)
    have he := commutator_level ((mem_principal hp r).1 hx) ((mem_principal hp r).1 (hhi hy))
      (hi hx) (hi (hhi hy))
    have hm := hlo ((mem_principal hp s).2 (Level.weaken he hp.1 (by omega)))
    simpa using W.1.mul_mem hm hy
  apply Subtype.ext
  ext x
  rw [CompactOpenSubgroup.mem_conj]
  constructor
  · intro h
    simpa [mul_assoc] using hw hg h
  · intro h
    simpa only [inv_inv] using hw ((principal hp n r).1.inv_mem hg) h

/-- The levels attached to two vertices at distance one differ by at most one. -/
theorem principal_neighbor {r s t : ℕ+} (hr : (r : ℤ) + 1 ≤ s) (ht : (s : ℤ) + 1 ≤ t)
    (a : Fin n → ℤ) (ha : ∀ i j, a i ≤ a j + 1) :
    (principal hp n t).1 ≤ ((principal hp n s).conj (torus π a)).1 ∧
      ((principal hp n s).conj (torus π a)).1 ≤ (principal hp n r).1 := by
  have hanti := (zpow_right_strictAnti₀ (valuation_pos (valuation F) π) hp.1).antitone
  constructor
  · intro x hx
    rw [CompactOpenSubgroup.mem_conj, mem_principal, at_torus]
    rw [mem_principal] at hx
    intro i j
    have := ha i j
    exact (hx i j).trans (hanti (by omega))
  · intro x hx
    rw [CompactOpenSubgroup.mem_conj, mem_principal, at_torus] at hx
    rw [mem_principal]
    intro i j
    have := ha j i
    exact (hx i j).trans (hanti (by omega))

end Langlands.Shimura.ClozelPadicPlace.Lattice
