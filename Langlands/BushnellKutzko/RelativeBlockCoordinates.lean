import Langlands.BushnellKutzko.BlockCoordinates
import Langlands.BushnellKutzko.RelativeSplittingLifts

/-! # Block coordinates of a lattice chain normalized by a field extension

Lifts `v i k ∈ L_i` of bases of the layers `L_i / L_{i+1}`, `0 ≤ i < e`, of a lattice chain
normalized by `E`, of period `e` over `𝔬_E`, form block coordinates of the chain
(`exists_blockCoordinates`): for each `i`, the vectors `v i k`, `k < f`, form an `E`-basis of
the block `i`. In the construction the coordinates allowed at relative level `m` are the
multiples `a ϖ ^ n`, `a ∈ 𝔬_E`, with `m ≤ e n` (`coordSet`).
-/

noncomputable section

open ValuativeRel IsLocalRing

namespace Langlands.BushnellKutzko.RelativeSplitting

universe uF uE uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  {V : Type uV} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  (𝓛 : LatticeChain 𝒪[F] F V) (hL : ∀ a : Eˣ, subfieldUnits F E V a ∈ 𝓛.stabilizer)

local notation "𝔬E" => subfieldIntegers F E
local notation "kE" => ResidueField (subfieldIntegers F E)

variable (F) in
/-- The coordinates allowed at relative level `m`: the multiples `a ϖ ^ n`, `a ∈ 𝔬_E`, with
`m ≤ e n`. -/
def coordSet (e : ℕ) (ϖ : E) (m : ℤ) : Set E :=
  {c | ∃ (n : ℤ) (a : 𝔬E), m ≤ (e : ℤ) * n ∧ c = (a : E) * ϖ ^ n}

include hL in
/-- **Block coordinates from lifts of layer bases.** Let `e` be the period of `𝓛` over the
integers of `E`, `b i` bases of the layers `L_i / L_{i+1}`, `0 ≤ i < e`, `v i k ∈ L_i` lifts
of the `b i k` and `ϖ` a uniformizer of `𝔬_E`. Then the `v i k` are the basis of block
coordinates of `𝓛` with the scalar `ϖ`. (The proof takes the coordinate sets
`coordSet F e ϖ`.) -/
theorem exists_blockCoordinates {e f : ℕ} (he : e = (𝓛.subfieldChain E hL).period)
    (b : ∀ i : Fin e, Module.Basis (Fin f) kE ((𝓛.subfieldChain E hL).Layer ((i : ℕ) : ℤ)))
    (v : Fin e → Fin f → V)
    (hv : ∀ (i : Fin e) (k : Fin f), v i k ∈ (𝓛.subfieldChain E hL).lattice ((i : ℕ) : ℤ))
    (hvb : ∀ (i : Fin e) (k : Fin f),
      (𝓛.subfieldChain E hL).intervalMk _ _ (v i k) (hv i k) = b i k)
    {ϖ : 𝔬E} (hϖ : Irreducible ϖ) :
    ∃ X : BlockCoordinates 𝓛 E e f, (∀ i k, X.basis (i, k) = v i k) ∧ X.ϖ = (ϖ : E) := by
  have hpos : (0 : ℤ) < (e : ℤ) := by
    rw [he]
    exact_mod_cast (𝓛.subfieldChain E hL).period_pos
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨B, hBv, hB, hBν⟩ := exists_basis_of_lifts 𝓛 hL hπ he b v hv hvb
  have hϖ0 : (ϖ : E) ≠ 0 := fun h0 => hϖ.ne_zero (Subtype.ext h0)
  refine ⟨⟨B, (ϖ : E), hϖ0, coordSet F e (ϖ : E), ?_, ?_, ?_, ?_, ?_, ?_⟩, hBv, rfl⟩
  · intro t x
    rw [mem_lattice_iff_repr 𝓛 hL hπ he hB hBν hϖ t x]
    refine forall_congr' fun i => forall_congr' fun k => ?_
    constructor
    · rintro ⟨n, a, hn, ha⟩
      exact ⟨n, a, by omega, ha⟩
    · rintro ⟨n, a, hn, ha⟩
      exact ⟨n, a, by omega, ha⟩
  · intro m
    refine ⟨max m 0, 0, ?_, by simp⟩
    have h1 : max m 0 ≤ (e : ℤ) * max m 0 :=
      le_mul_of_one_le_left (le_max_right _ _) (by omega)
    have h2 := le_max_left m 0
    omega
  · intro m q c
    constructor
    · rintro ⟨n, a, hn, ha⟩
      refine ⟨n - q, a, by rw [mul_sub]; linarith, ?_⟩
      have hc : c = (ϖ : E) ^ (-q) * ((ϖ : E) ^ q * c) := by
        rw [← mul_assoc, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, one_mul]
      rw [hc, ha, zpow_sub₀ hϖ0, zpow_neg]
      ring
    · rintro ⟨n, a, hn, rfl⟩
      refine ⟨n + q, a, by rw [mul_add]; linarith, ?_⟩
      rw [zpow_add₀ hϖ0]
      ring
  · intro m hm c hc
    obtain ⟨n, a, hn, ha⟩ := hc
    refine ⟨n, a, ?_, ha⟩
    rcases hn.lt_or_eq with h | h
    · omega
    · exact absurd ⟨n, h⟩ hm
  · exact ⟨0, 1, by simp, by simp⟩
  · rintro ⟨n, a, hn, ha⟩
    have hn1 : 1 ≤ n := by
      by_contra h
      have : (e : ℤ) * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le (by omega)
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at ha
    have h1 : (1 : 𝔬E) = a * ϖ ^ (k + 1) := Subtype.ext (by simpa using ha)
    exact hϖ.not_isUnit (IsUnit.of_mul_eq_one (a * ϖ ^ k) (by rw [h1]; ring))

end Langlands.BushnellKutzko.RelativeSplitting
