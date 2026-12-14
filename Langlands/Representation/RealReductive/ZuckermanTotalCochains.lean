import Langlands.Representation.RealReductive.ZuckermanPairingBound
import Langlands.Representation.RealReductive.ZuckermanPositiveRank

/-! # The exterior pairing on the sum of all cochain degrees -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean Module CochainFamily

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (s : LieSubalgebra ℂ L) (m : ℕ)

/-- Relative cochains in degrees zero through `m`. -/
abbrev TotalCochains := ∀ i : Fin (m+1), relativeCochains π s i.val

/-- Coboundaries in degrees zero through `m`. -/
abbrev TotalBoundaries := ∀ i : Fin (m+1), relativeCoboundaries π s i.val

/-- Extend a finite collection of relative cochains by zero in higher degrees. -/
def totalFamily : TotalCochains π s m →ₗ[ℂ] CochainFamily L V where
  toFun x := ∑ i : Fin (m+1), homogeneous i.val (x i).val
  map_add' x y := by simp only [Pi.add_apply, Submodule.coe_add, map_add, Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul,
    Finset.smul_sum, RingHom.id_apply]

theorem totalFamily_apply (x : TotalCochains π s m) (i : Fin (m+1)) :
    totalFamily π s m x i.val = (x i).val := by
  change (∑ j : Fin (m+1), homogeneous j.val (x j).val) i.val = _
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), homogeneous_same]
  intro j _ hj
  exact homogeneous_ne _ (fun h => hj (Fin.ext h.symm))

theorem totalFamily_injective : Function.Injective (totalFamily π s m) := by
  intro x y he
  funext i
  exact Subtype.ext (by rw [← totalFamily_apply, ← totalFamily_apply, he])

theorem totalFamily_horizontal (x : TotalCochains π s m) (H : L) (hH : H ∈ s) :
    ins H (totalFamily π s m x) = 0 := by
  change ins H (∑ j : Fin (m+1), homogeneous j.val (x j).val) = _
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => ins_relative (x j).property H hH

theorem totalFamily_weight (x : TotalCochains π s m) :
    HasWeight π (0 : s →ₗ[ℂ] ℂ) (totalFamily π s m x) := by
  intro H
  rw [LinearMap.zero_apply, zero_smul]
  change deriv π H (∑ j : Fin (m+1), homogeneous j.val (x j).val) = _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  funext n
  apply AlternatingMap.ext
  intro v
  rw [deriv_apply]
  by_cases hn : n = j.val
  · subst n
    rw [homogeneous_same, (x j).property.2 H H.property, sub_self]
    rfl
  simp [homogeneous_ne _ hn]

/-- The componentwise inclusion of boundaries into cochains. -/
def boundaryInclusion : TotalBoundaries π s m →ₗ[ℂ] TotalCochains π s m where
  toFun b i := ⟨(b i).val.val, (b i).val.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem boundaryInclusion_injective : Function.Injective (boundaryInclusion π s m) := by
  intro b c h
  funext i
  exact Subtype.ext (Subtype.ext (congrArg (fun z : relativeCochains π s i.val => z.val) (congrFun h i)))

variable {π s m}

namespace ExteriorPairing

variable (P : ExteriorPairing π s)

/-- Diagonal with reversal on the direct sum of relative cochains. -/
def totalValue (m : ℕ) (x : TotalCochains π s m) : ℝ :=
  reversedValue P.σ P.B P.args (totalFamily π s m x)

private theorem left_boundary (b : TotalBoundaries π s m) {q : ℕ} (z : relativeCocycles π s q) :
    exteriorPair P.σ P.B P.args (reversal (totalFamily π s m (boundaryInclusion π s m b)))
      (homogeneous q z.val) = 0 := by
  change exteriorPair P.σ P.B P.args
    (reversal (∑ i : Fin (m+1), homogeneous i.val (b i).val.val)) _ = _
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [reversal_homogeneous, map_smul, LinearMap.smul_apply, P.left_zero _ _ (b i).property, smul_zero]

private theorem right_boundary (b : TotalBoundaries π s m) {q : ℕ} (z : relativeCocycles π s q) :
    exteriorPair P.σ P.B P.args (reversal (homogeneous q z.val))
      (totalFamily π s m (boundaryInclusion π s m b)) = 0 := by
  change exteriorPair P.σ P.B P.args _ (∑ i : Fin (m+1), homogeneous i.val (b i).val.val) = _
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [reversal_homogeneous, map_smul, LinearMap.smul_apply, P.right_zero _ _ (b i).property, smul_zero]

theorem totalValue_boundary (b : TotalBoundaries π s m) :
    P.totalValue m (boundaryInclusion π s m b) = 0 := by
  unfold totalValue reversedValue
  change (exteriorPair P.σ P.B P.args _ (∑ i : Fin (m+1), homogeneous i.val (b i).val.val)).re = _
  rw [map_sum, Finset.sum_eq_zero (fun i _ => P.left_boundary b (b i).val), Complex.zero_re]

theorem totalValue_sub_boundary (b : TotalBoundaries π s m) {q : ℕ} (z : relativeCocycles π s q)
    (x : TotalCochains π s m) (hx : totalFamily π s m x = homogeneous q z.val) :
    P.totalValue m (x - boundaryInclusion π s m b) =
      (reversalSign q * P.pairing q q ((relativeCoboundaries π s q).mkQ z)
        ((relativeCoboundaries π s q).mkQ z)).re := by
  have hz := P.totalValue_boundary b
  unfold totalValue reversedValue at hz ⊢
  simp only [map_sub, hx, LinearMap.sub_apply, P.left_boundary, P.right_boundary, Complex.sub_re,
    hz, Complex.zero_re, sub_zero]
  rw [P.pairing_mkQ, reversal_homogeneous, map_smul, LinearMap.smul_apply, smul_eq_mul]

end ExteriorPairing

variable (π s m)

/-- The sum of cochain dimensions is the sum of cohomology dimensions plus
twice the sum of boundary dimensions when the complex ends at `m`. -/
theorem total_rank (hf : ∀ i, FiniteDimensional ℂ (relativeCochains π s i))
    (ht : Subsingleton (relativeCochains π s (m+1))) :
    (finrank ℂ (TotalCochains π s m) : ℤ) = 2 * finrank ℂ (TotalBoundaries π s m) +
      ∑ i ∈ Finset.range (m+1), (finrank ℂ (relativeLieAlgebraCohomology π s i) : ℤ) := by
  let (i : ℕ) : FiniteDimensional ℂ (relativeCochains π s i) := hf i
  let (i : ℕ) : FiniteDimensional ℂ (relativeCocycles π s i) :=
    Submodule.finiteDimensional_of_le (show relativeCocycles π s i ≤ relativeCochains π s i from inf_le_left)
  let b (i : ℕ) : ℤ := finrank ℂ (relativeCoboundaries π s i)
  have h0 : b 0 = 0 := by
    have : Subsingleton (relativeCoboundaries π s 0) := by rw [relativeCoboundaries]; infer_instance
    simp [b, finrank_zero_of_subsingleton]
  have hm : b (m+1) = 0 := by
    have h := finrank_relativeCochains π s (m+1)
    rw [finrank_zero_of_subsingleton] at h
    unfold b
    omega
  have he : ∑ i ∈ Finset.range (m+1), b (i+1) = ∑ i ∈ Finset.range (m+1), b i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_range_sub, h0, hm, sub_zero]
  let (i : Fin (m+1)) : Module.Free ℂ (relativeCoboundaries π s i.val) := Module.Free.of_divisionRing ℂ ↥(relativeCoboundaries π s i.val)
  unfold TotalCochains TotalBoundaries
  rw [finrank_pi_fintype, finrank_pi_fintype, Nat.cast_sum, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => (finrank ℂ (relativeCochains π s i) : ℤ)),
    Fin.sum_univ_eq_sum_range b]
  simp only [finrank_relativeCochains, Nat.cast_add, Finset.sum_add_distrib]
  unfold b at *
  rw [he]
  ring

namespace ExteriorPairing

open private onto_of_rank from Langlands.Representation.RealReductive.ZuckermanPositiveRank

private theorem positive_after_subtracting {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (T : N →ₗ[ℂ] M) (hi : Function.Injective T) (Q : M → ℝ) (hz : ∀ b, Q (T b) = 0)
    {n : ℤ} (hp : PositiveBound Q n) (hd : (finrank ℂ M : ℤ) ≤ n + 2 * finrank ℂ N)
    (x : M) (hx : ∀ b, x ≠ T b) : ∃ b, 0 < Q (x - T b) := by
  obtain ⟨U, hU, hu⟩ := hp
  have hs : Function.Surjective (U.mkQ.comp T) := by
    refine onto_of_rank (V := N) (W := M ⧸ U) _ ?_ ?_
    · have h := Submodule.finrank_quotient_add_finrank U
      omega
    intro b hb
    by_contra hn
    have h := hU _ ((Submodule.Quotient.mk_eq_zero U).mp hb)
      (fun he => hn (hi (he.trans (map_zero T).symm)))
    exact h.ne' (hz b)
  obtain ⟨b, hb⟩ := hs (U.mkQ x)
  refine ⟨b, hU _ ?_ (sub_ne_zero.mpr (hx b))⟩
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ (x - T b) = 0
  rw [map_sub, sub_eq_zero]
  exact hb.symm

variable {π s m} (P : ExteriorPairing π s)

private theorem representative {q : ℕ} (hq : q ≤ m) (z : relativeCocycles π s q)
    (hx : (relativeCoboundaries π s q).mkQ z ≠ 0) :
    ∃ y : TotalCochains π s m, totalFamily π s m y = homogeneous q z.val ∧
      ∀ b, y ≠ boundaryInclusion π s m b := by
  let j : Fin (m+1) := ⟨q, Nat.lt_succ_of_le hq⟩
  let y : TotalCochains π s m := Pi.single j (⟨z.val, z.property.1⟩ : relativeCochains π s j.val)
  refine ⟨y, ?_, ?_⟩
  · change (∑ i : Fin (m+1), homogeneous i.val (y i).val) = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [y, j]
    intro i _ hi
    simp [y, Pi.single_eq_of_ne hi]
  intro b he
  have he' : (⟨z.val, z.property.1⟩ : relativeCochains π s j.val) = boundaryInclusion π s m b j := by
    simpa only [y, Pi.single_eq_same] using congrFun he j
  have he'' : z = (b j).val := Subtype.ext (congrArg (fun u : relativeCochains π s j.val => u.val) he')
  apply hx
  apply (Submodule.Quotient.mk_eq_zero (relativeCoboundaries π s q)).mpr
  rw [he'']
  exact (b j).property

private theorem finiteTotal (hf : ∀ i, FiniteDimensional ℂ (relativeCochains π s i)) :
    FiniteDimensional ℂ (TotalCochains π s m) := by
  let (i : Fin (m+1)) : FiniteDimensional ℂ (relativeCochains π s i.val) := hf _
  unfold TotalCochains
  infer_instance

private theorem finiteB [FiniteDimensional ℂ (TotalCochains π s m)] :
    FiniteDimensional ℂ (TotalBoundaries π s m) :=
  FiniteDimensional.of_injective (V := TotalBoundaries π s m) (V₂ := TotalCochains π s m)
    (boundaryInclusion π s m) (boundaryInclusion_injective π s m)

attribute [local irreducible] boundaryInclusion totalValue

private theorem total_subtract (hf : ∀ i, FiniteDimensional ℂ (relativeCochains π s i))
    (ht : Subsingleton (relativeCochains π s (m+1))) {n : ℤ} (hp : PositiveBound (P.totalValue m) n)
    (hd : ∑ i ∈ Finset.range (m+1), (finrank ℂ (relativeLieAlgebraCohomology π s i) : ℤ) ≤ n)
    (y : TotalCochains π s m) (hn : ∀ b, y ≠ boundaryInclusion π s m b) :
    ∃ b, 0 < P.totalValue m (y - boundaryInclusion π s m b) := by
  let : FiniteDimensional ℂ (TotalCochains π s m) := finiteTotal (m := m) hf
  let : FiniteDimensional ℂ (TotalBoundaries π s m) := finiteB (π := π) (s := s) (m := m)
  have hr := total_rank π s m hf ht
  have hr' : (finrank ℂ (TotalCochains π s m) : ℤ) ≤ n + 2 * finrank ℂ (TotalBoundaries π s m) := by
    rw [hr, add_comm]; exact add_le_add_left hd _
  have sub := positive_after_subtracting (n := n) (M := TotalCochains π s m)
    (N := TotalBoundaries π s m) (boundaryInclusion π s m)
    (boundaryInclusion_injective π s m) (P.totalValue m) (P.totalValue_boundary (m := m)) hp hr'
  exact sub y hn

theorem positive_of_total (hf : ∀ i, FiniteDimensional ℂ (relativeCochains π s i))
    (ht : Subsingleton (relativeCochains π s (m+1))) {n : ℤ} (hp : PositiveBound (P.totalValue m) n)
    (hd : ∑ i ∈ Finset.range (m+1), (finrank ℂ (relativeLieAlgebraCohomology π s i) : ℤ) ≤ n)
    {q : ℕ} (hq : q ≤ m) (x : relativeLieAlgebraCohomology π s q) (hx : x ≠ 0) :
    0 < (reversalSign q * P.pairing q q x x).re := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s q).mkQ_surjective x
  obtain ⟨y, hy, hn⟩ := representative hq z hx
  obtain ⟨b, hb⟩ := P.total_subtract hf ht hp hd y hn
  rwa [P.totalValue_sub_boundary b z y hy] at hb

end ExteriorPairing
end Langlands.RealReductive.Zuckerman
