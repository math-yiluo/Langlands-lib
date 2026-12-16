import Langlands.GroupScheme.Loop.LatticeTruncation
import Langlands.GroupScheme.Loop.LatticeBaseChangeProof

/-! # Bounded disc submodules and invariant finite windows -/

noncomputable section

open Matrix

universe u

namespace Langlands.GroupScheme.Loop
namespace Lattice

variable {r N : ℕ} {A B : Type u} [CommRing A] [CommRing B]

/-- Shift all degrees by an integer. -/
def translate (r : ℕ) (A : Type u) [CommRing A] (d : ℤ) : Columns r A →ₗ[PowerSeries A] Columns r A :=
  (HahnSeries.single d (1 : A) : LaurentSeries A) • LinearMap.id

lemma translate_coeff (d : ℤ) (x : Columns r A) (i : Fin r) (k : ℤ) :
    (translate r A d x i).coeff k = (x i).coeff (k - d) := by
  change (HahnSeries.single d (1 : A) * x i).coeff k = _
  rw [HahnSeries.coeff_single_mul, one_mul]

lemma translate_nat (n : ℕ) (x : Columns r A) :
    translate r A n x = (PowerSeries.X ^ n : PowerSeries A) • x := by
  funext i
  change HahnSeries.single (n : ℤ) (1 : A) * x i = (PowerSeries.X ^ n : PowerSeries A) • x i
  rw [Algebra.smul_def, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow]

lemma translate_neg (d : ℤ) (x : Columns r A) :
    translate r A d (translate r A (-d) x) = x := by
  funext i
  ext k
  rw [translate_coeff, translate_coeff, sub_neg_eq_add, sub_add_cancel]

/-- The shifted standard lattice `t^d A[[t]]^r`. -/
def band (r : ℕ) (A : Type u) [CommRing A] (d : ℤ) : DiscSubmodule r A :=
  (standard r A).map (translate r A d)

lemma mem_standard_iff (x : Columns r A) :
    x ∈ standard r A ↔ ∀ i k, k < 0 → (x i).coeff k = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i k hk
    change (y i : LaurentSeries A).coeff k = 0
    simp [PowerSeries.coeff_coe, hk]
  · intro h
    refine ⟨fun i => PowerSeries.mk fun n => (x i).coeff n, ?_⟩
    funext i
    ext k
    change ((PowerSeries.mk fun n => (x i).coeff n : PowerSeries A) : LaurentSeries A).coeff k = _
    rw [PowerSeries.coeff_coe]
    split
    · exact (h _ _ ‹_›).symm
    · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (by omega)]

lemma mem_band_iff {x : Columns r A} {d : ℤ} :
    x ∈ band r A d ↔ ∀ i k, k < d → (x i).coeff k = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ i k hk
    rw [translate_coeff]
    exact (mem_standard_iff y).mp hy i _ (by omega)
  · intro h
    refine ⟨translate r A (-d) x, (mem_standard_iff _).mpr ?_, translate_neg d x⟩
    intro i k hk
    rw [translate_coeff]
    exact h i _ (by omega)

lemma band_anti {d e : ℤ} (h : d ≤ e) : band r A e ≤ band r A d :=
  fun _ hx => mem_band_iff.mpr fun i k hk => mem_band_iff.mp hx i k (lt_of_lt_of_le hk h)

lemma bounds_iff {L : DiscSubmodule r A} :
    HasBounds N L ↔ band r A N ≤ L ∧ L ≤ band r A (-(N : ℤ)) := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨x, hx, rfl⟩
      rw [translate_nat]; exact h.1 x hx
    · intro x hx
      refine ⟨_, h.2 x hx, ?_⟩
      rw [← translate_nat]
      simpa using translate_neg (-(N : ℤ)) x
  · rintro ⟨hl, hu⟩
    constructor
    · intro x hx
      exact hl ⟨x, hx, translate_nat N x⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hu hx
      rwa [← translate_nat, translate_neg]

lemma block_apply (x : Columns r A) (i : Index r N) :
    block r N A x i = (x i.2).coeff ((i.1.val : ℤ) - N) := rfl

lemma block_surjective (v : Index r N → A) :
    ∃ x ∈ band r A (-(N : ℤ)), block r N A x = v := by
  let y : Fin r → PowerSeries A := fun i => PowerSeries.mk fun n =>
    if h : n < N + N then v (⟨n, h⟩, i) else 0
  refine ⟨_, ⟨includeDisc r A y, ⟨y, rfl⟩, rfl⟩, ?_⟩
  funext i
  rw [block_apply, translate_coeff, sub_neg_eq_add, sub_add_cancel]
  change (y i.2 : LaurentSeries A).coeff (i.1.val : ℤ) = _
  rw [LaurentSeries.coeff_coe_powerSeries]
  simp [y, i.1.isLt]

lemma block_eq_zero_iff {x : Columns r A} (hx : x ∈ band r A (-(N : ℤ))) :
    block r N A x = 0 ↔ x ∈ band r A N := by
  constructor
  · intro he
    apply mem_band_iff.mpr
    intro i k hk
    by_cases h : k < -(N : ℤ)
    · exact mem_band_iff.mp hx _ _ h
    let j : Fin (N + N) := ⟨(k + N).toNat, by omega⟩
    have hj : (j.val : ℤ) - N = k := by dsimp [j]; omega
    have hz := congrFun he (j, i)
    rw [block_apply] at hz
    change (x i).coeff ((j.val : ℤ) - N) = 0 at hz
    rwa [hj] at hz
  · intro h
    funext i
    rw [block_apply]
    exact mem_band_iff.mp h _ _ (by have := i.1.isLt; omega)

lemma mem_of_block_mem {L : DiscSubmodule r A} (hL : HasBounds N L)
    {x : Columns r A} (hx : x ∈ band r A (-(N : ℤ))) (hm : block r N A x ∈ truncate N L) :
    x ∈ L := by
  obtain ⟨y, hy, he⟩ := hm
  have hb := bounds_iff.mp hL
  have hsub := (block_eq_zero_iff (N := N) (Submodule.sub_mem _ hx (hb.2 hy))).mp
    (by rw [map_sub, he, sub_self])
  simpa using L.add_mem (hb.1 hsub) hy

lemma X_coeff (x : Columns r A) (i : Fin r) (k : ℤ) :
    (((PowerSeries.X : PowerSeries A) • x) i).coeff k = (x i).coeff (k - 1) := by
  have h := translate_coeff (1 : ℕ) x i k
  rwa [translate_nat, pow_one, Nat.cast_one] at h

lemma block_shift {x : Columns r A} (hx : x ∈ band r A (-(N : ℤ))) :
    block r N A ((PowerSeries.X : PowerSeries A) • x) = shift r N A *ᵥ block r N A x := by
  funext i
  rw [block_apply, X_coeff, Matrix.mulVec, dotProduct]
  by_cases hi : i.1.val = 0
  · rw [mem_band_iff.mp hx _ _ (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro j _
    simp [shift, hi]
  · let j : Index r N := (⟨i.1.val - 1, by have := i.1.isLt; omega⟩, i.2)
    rw [Finset.sum_eq_single j]
    · have hj : i.1.val = j.1.val + 1 := by dsimp [j]; omega
      have he : (i.1.val : ℤ) - N - 1 = j.1.val - (N : ℤ) := by omega
      rw [he, block_apply]
      have hs : shift r N A i j = 1 := by simp [shift, hj, show j.2 = i.2 from rfl]
      rw [hs, one_mul]
    · intro k _ hk
      have h : ¬(i.1.val = k.1.val + 1 ∧ i.2 = k.2) := by
        rintro ⟨h₁, h₂⟩
        apply hk
        exact Prod.ext (Fin.ext (by dsimp [j]; omega)) h₂.symm
      simp [shift, h]
    · simp

lemma truncate_stable {L : DiscSubmodule r A} (h : HasBounds N L) :
    ∀ v ∈ truncate N L, shift r N A *ᵥ v ∈ truncate N L := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, L.smul_mem PowerSeries.X hx, block_shift ((bounds_iff.mp h).2 hx)⟩

/-- On a bounded interval a power series acts through the shift and constants. -/
lemma stable_smul {U : Submodule A (Index r N → A)}
    (hU : ∀ v ∈ U, shift r N A *ᵥ v ∈ U)
    (m : ℕ) (x : Columns r A) (hx : x ∈ band r A (-(N : ℤ)))
    (hm : x ∈ band r A ((N : ℤ) - m)) (hv : block r N A x ∈ U) (a : PowerSeries A) :
    block r N A (a • x) ∈ U := by
  induction m generalizing x a with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at hm
    rw [(block_eq_zero_iff (Submodule.smul_mem _ a hx)).mpr (Submodule.smul_mem _ _ hm)]
    exact U.zero_mem
  | succ m ih =>
    let y := (PowerSeries.X : PowerSeries A) • x
    have hy : y ∈ band r A ((N : ℤ) - m) := by
      apply mem_band_iff.mpr
      intro i k hk
      unfold y
      rw [X_coeff]
      exact mem_band_iff.mp hm _ _ (by omega)
    have ht : block r N A y ∈ U := by
      unfold y
      rw [block_shift hx]
      exact hU _ hv
    rw [PowerSeries.eq_X_mul_shift_add_const a, add_smul, mul_comm, mul_smul, map_add]
    apply U.add_mem (ih y (Submodule.smul_mem _ _ hx) hy ht _)
    change block r N A (algebraMap A (PowerSeries A) _ • x) ∈ U
    rw [IsScalarTower.algebraMap_smul, map_smul]
    exact U.smul_mem _ hv

/-- Inverse image of a shift-stable submodule in the upper bound. -/
def recover (U : Submodule A (Index r N → A)) (hU : ∀ v ∈ U, shift r N A *ᵥ v ∈ U) :
    DiscSubmodule r A where
  carrier := {x | x ∈ band r A (-(N : ℤ)) ∧ block r N A x ∈ U}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun ⟨hx, hu⟩ ⟨hy, hv⟩ =>
    ⟨Submodule.add_mem _ hx hy, by rw [map_add]; exact U.add_mem hu hv⟩
  smul_mem' a x hx := ⟨Submodule.smul_mem _ a hx.1,
    stable_smul hU (N + N) x hx.1 (band_anti (by omega) hx.1) hx.2 a⟩

lemma existsUnique_truncate (U : Submodule A (Index r N → A))
    (hU : ∀ v ∈ U, shift r N A *ᵥ v ∈ U) :
    ∃! L : DiscSubmodule r A, HasBounds N L ∧ truncate N L = U := by
  refine ⟨recover U hU, ⟨bounds_iff.mpr ⟨?_, fun _ h => h.1⟩, ?_⟩, ?_⟩
  · intro x hx
    have hu := band_anti (show -(N : ℤ) ≤ N by omega) hx
    exact ⟨hu, by rw [(block_eq_zero_iff hu).mpr hx]; exact U.zero_mem⟩
  · apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := block_surjective v
      exact ⟨x, ⟨hx, hv⟩, rfl⟩
  · rintro L ⟨h, rfl⟩
    exact le_antisymm (fun x hx => ⟨(bounds_iff.mp h).2 hx, x, hx, rfl⟩)
      (fun _ hx => mem_of_block_mem h hx.1 hx.2)

lemma shift_map (f : A →+* B) : (shift r N A).map f = shift r N B := by
  ext i j
  simp [shift, apply_ite f]

lemma truncate_extend (f : A →+* B) {L : DiscSubmodule r A} (h : HasBounds N L) :
    truncate N (extend f L) =
      Submodule.span B ((fun x => f ∘ x) '' (truncate N L : Set (Index r N → A))) := by
  let V := Submodule.span B ((fun x => f ∘ x) '' (truncate N L : Set (Index r N → A)))
  have hV : ∀ v ∈ V, shift r N B *ᵥ v ∈ V := by
    intro v hv
    unfold V at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine Submodule.subset_span ⟨_, truncate_stable h y hy, ?_⟩
      funext i
      rw [← shift_map (r := r) (N := N) f]
      exact f.map_mulVec (shift r N A) y i
    | zero => simp
    | add _ _ _ _ hx hy => rw [Matrix.mulVec_add]; exact V.add_mem hx hy
    | smul a y _ hy => rw [Matrix.mulVec_smul]; exact V.smul_mem a hy
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hs : extend f L ≤ recover V hV := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(bounds_iff.mp (h.extend f)).2 (mapColumns_mem_extend f hy),
        Submodule.subset_span ⟨block r N A y, ⟨y, hy, rfl⟩, rfl⟩⟩
    exact (hs hx).2
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, mapColumns_mem_extend f (L := L) hy, rfl⟩

private lemma mem_coord_iff {I : Type} [Fintype I] [DecidableEq I] (s : Set I) (v : I → A) :
    v ∈ Submodule.span A ((fun i => Pi.single i (1 : A)) '' s) ↔ ∀ i, i ∉ s → v i = 0 := by
  constructor
  · intro hv i hi
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact Pi.single_eq_of_ne (show i ≠ j from fun h => hi (h.symm ▸ hj)) _
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a y _ hy => simp [hy]
  · intro h
    have he : v = ∑ i, v i • (Pi.single i (1 : A) : I → A) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · simp [h i hi]

private lemma mem_coord_block {d : ℤ} (hd : d ≤ N) (s : Set (Index r N))
    (hs : ∀ i : Index r N, i ∈ s ↔ d ≤ (i.1.val : ℤ) - N)
    {x : Columns r A} (hx : x ∈ band r A (-(N : ℤ))) :
    block r N A x ∈ Submodule.span A ((fun i => Pi.single i (1 : A)) '' s) ↔
      x ∈ band r A d := by
  rw [mem_coord_iff, mem_band_iff]
  simp only [hs, not_le, block_apply]
  constructor
  · intro h i k hk
    by_cases hu : k < -(N : ℤ)
    · exact mem_band_iff.mp hx i _ hu
    let j : Fin (N + N) := ⟨(k + N).toNat, by omega⟩
    have hj : (j.val : ℤ) - N = k := by dsimp [j]; omega
    rw [← hj]
    exact h (j, i) (hj ▸ hk : (j.val : ℤ) - N < d)
  · exact fun h i hi => h _ _ hi

lemma previous_bound {L : DiscSubmodule r A} (h : HasBounds (N + 1) L) :
    HasBounds N L ↔
      Submodule.span A ((fun i => Pi.single i (1 : A)) ''
        {i : Index r (N + 1) | i.1.val = N + N + 1}) ≤ truncate (N + 1) L ∧
      truncate (N + 1) L ≤ Submodule.span A ((fun i => Pi.single i (1 : A)) ''
        {i : Index r (N + 1) | i.1.val ≠ 0}) := by
  have hl {x : Columns r A} := mem_coord_block (x := x) (N := N + 1) (r := r) (A := A) (d := N) (by omega)
    {i | i.1.val = N + N + 1} (by intro i; have := i.1.isLt; simp only [Set.mem_ofPred_eq]; omega)
  have hu {x : Columns r A} := mem_coord_block (x := x) (N := N + 1) (r := r) (A := A) (d := -(N : ℤ)) (by omega)
    {i | i.1.val ≠ 0} (by intro i; simp only [Set.mem_ofPred_eq]; omega)
  rw [bounds_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := block_surjective v
      exact ⟨x, h₁ ((hl hx).mp hv), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hu ((bounds_iff.mp h).2 hx)).mpr (h₂ hx)
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro x hx
      have hb : x ∈ band r A (-((N + 1 : ℕ) : ℤ)) := band_anti (by omega) hx
      exact mem_of_block_mem h hb (h₁ ((hl hb).mpr hx))
    · intro x hx
      exact (hu ((bounds_iff.mp h).2 hx)).mp (h₂ ⟨x, hx, rfl⟩)

end Lattice

/-- Finite truncation, arbitrary coefficient change and the previous bound. -/
theorem latticeTruncation : LatticeTruncationStatement.{u} := by
  intro r N A _
  exact ⟨fun _ h => Lattice.truncate_stable h, Lattice.existsUnique_truncate,
    fun f _ h => ⟨h.extend f, Lattice.truncate_extend f h⟩,
    fun _ h => Lattice.previous_bound h⟩

end Langlands.GroupScheme.Loop
