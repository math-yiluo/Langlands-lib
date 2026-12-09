import Langlands.HarmonicAnalysis.EulerPoincare.MatrixLatticeVolume

/-! # Reduction of parahoric subgroups of `GL_m(D)`

Let `D` be a central division algebra over a nonarchimedean local field `K`, with integers
`𝒪_D`, maximal ideal `𝔭_D` and residue field `k_D`. This module shows that an integral matrix
`X ∈ M_m(𝒪_D)` whose reduction `X̄ ∈ M_m(k_D)` is invertible is itself invertible with
`X⁻¹ ∈ M_m(𝒪_D)`, and describes the parahoric subgroups `P_t` with `0 ∈ t ⊆ {0, …, m-1}` by
reduction: `P_t` consists of the integral matrices whose reduction is invertible and vanishes in
the entries `(a, b)` with `b + s < m ≤ a + s` for some `s ∈ t`.
-/

noncomputable section

open Matrix Langlands.CentralDivision

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}

section Residue

theorem resD_coe (x : integers K D) : resD K D (x : D) = residueMap K D x := by
  simp only [resD, x.2, ↓reduceDIte]

theorem resD_zero : resD K D (0 : D) = 0 := by
  have h := resD_coe (K := K) (D := D) 0
  rwa [ZeroMemClass.coe_zero, map_zero] at h

theorem resD_one : resD K D (1 : D) = 1 := by
  have h := resD_coe (K := K) (D := D) 1
  rwa [OneMemClass.coe_one, map_one] at h

/-- An integral element has residue `0` exactly when it lies in `𝔭_D`. -/
theorem resD_eq_zero_iff {y : D} (hy : y ∈ lattice K D 0) :
    resD K D y = 0 ↔ y ∈ lattice K D 1 := by
  rw [← resD_zero (K := K), resD_eq_resD_iff hy (lattice K D 0).zero_mem, sub_zero]

theorem one_mem_lattice_zero : (1 : D) ∈ lattice K D 0 :=
  coe_mem_lattice_zero (K := K) (D := D) 1

/-- The residue is additive and multiplicative on sums of products of integral elements. -/
theorem resD_sum_mul {ι : Type*} (s : Finset ι) (f g : ι → D)
    (hf : ∀ i, f i ∈ lattice K D 0) (hg : ∀ i, g i ∈ lattice K D 0) :
    resD K D (∑ i ∈ s, f i * g i) = ∑ i ∈ s, resD K D (f i) * resD K D (g i) := by
  let f' : ι → integers K D := fun i => ⟨f i, mem_lattice_zero_iff_le_one.mp (hf i)⟩
  let g' : ι → integers K D := fun i => ⟨g i, mem_lattice_zero_iff_le_one.mp (hg i)⟩
  have h : ∑ i ∈ s, f i * g i = ((∑ i ∈ s, f' i * g' i : integers K D) : D) := by
    rw [← (integers K D).subtype_apply, map_sum]
    rfl
  rw [h, resD_coe, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← resD_coe, ← resD_coe]

theorem matResidue_zero_apply (X : Matrix (Fin m) (Fin m) D) (a b : Fin m) :
    matResidue K D m 0 X a b = resD K D (X a b) := by
  rw [matResidue_apply, neg_zero, zpow_zero, one_mul]

theorem mul_mem_matLattice {i j : ℤ} {X Y : Matrix (Fin m) (Fin m) D}
    (hX : X ∈ matLattice K D m i) (hY : Y ∈ matLattice K D m j) :
    X * Y ∈ matLattice K D m (i + j) := fun a b => by
  rw [mul_apply]
  exact AddSubgroup.sum_mem _ fun c _ => mul_mem_lattice (hX a c) (hY c b)

theorem one_mem_matLattice_zero : (1 : Matrix (Fin m) (Fin m) D) ∈ matLattice K D m 0 :=
  fun a b => by
    rw [one_apply]
    split_ifs
    · exact one_mem_lattice_zero
    · exact (lattice K D 0).zero_mem

theorem pow_mem_matLattice_zero {X : Matrix (Fin m) (Fin m) D} (hX : X ∈ matLattice K D m 0)
    (n : ℕ) : X ^ n ∈ matLattice K D m 0 := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem_matLattice_zero
  | succ n ih =>
    rw [pow_succ]
    simpa using mul_mem_matLattice ih hX

theorem matResidue_zero_mul {X Y : Matrix (Fin m) (Fin m) D} (hX : X ∈ matLattice K D m 0)
    (hY : Y ∈ matLattice K D m 0) :
    matResidue K D m 0 (X * Y) = matResidue K D m 0 X * matResidue K D m 0 Y := by
  ext a b
  rw [matResidue_zero_apply, mul_apply, resD_sum_mul _ _ _ (hX a) (fun c => hY c b), mul_apply]
  simp only [matResidue_zero_apply]

theorem matResidue_zero_one : matResidue K D m 0 (1 : Matrix (Fin m) (Fin m) D) = 1 := by
  ext a b
  rw [matResidue_zero_apply, one_apply, one_apply]
  split_ifs
  · exact resD_one
  · exact resD_zero

theorem matResidue_zero_pow {X : Matrix (Fin m) (Fin m) D} (hX : X ∈ matLattice K D m 0)
    (n : ℕ) : matResidue K D m 0 (X ^ n) = matResidue K D m 0 X ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, matResidue_zero_one]
  | succ n ih =>
    rw [pow_succ, matResidue_zero_mul (pow_mem_matLattice_zero hX n) hX, ih, pow_succ]

theorem vecMul_mem_lattice {i j : ℤ} {v : Fin m → D} {X : Matrix (Fin m) (Fin m) D}
    (hv : ∀ a, v a ∈ lattice K D i) (hX : X ∈ matLattice K D m j) (b : Fin m) :
    (v ᵥ* X) b ∈ lattice K D (i + j) := by
  simp only [vecMul, dotProduct]
  exact AddSubgroup.sum_mem _ fun a _ => mul_mem_lattice (hv a) (hX a b)

theorem resD_vecMul {v : Fin m → D} {X : Matrix (Fin m) (Fin m) D}
    (hv : ∀ a, v a ∈ lattice K D 0) (hX : X ∈ matLattice K D m 0) (b : Fin m) :
    resD K D ((v ᵥ* X) b) = ((fun a => resD K D (v a)) ᵥ* matResidue K D m 0 X) b := by
  simp only [vecMul, dotProduct]
  rw [resD_sum_mul _ _ _ hv (fun a => hX a b)]
  simp only [matResidue_zero_apply]

end Residue

section Units

/-- If `X ∈ M_m(𝒪_D)` has invertible reduction, an integral row vector `v` with `v X ≡ 0`
modulo `𝔭_D` is itself `≡ 0` modulo `𝔭_D`. -/
theorem mem_lattice_one_of_vecMul {X : Matrix (Fin m) (Fin m) D} (hX : X ∈ matLattice K D m 0)
    (hu : IsUnit (matResidue K D m 0 X)) {v : Fin m → D} (hv : ∀ a, v a ∈ lattice K D 0)
    (hvX : ∀ b, (v ᵥ* X) b ∈ lattice K D 1) (a : Fin m) : v a ∈ lattice K D 1 := by
  have h0 : (fun a => resD K D (v a)) ᵥ* matResidue K D m 0 X = 0 ᵥ* matResidue K D m 0 X := by
    rw [zero_vecMul]
    funext b
    rw [← resD_vecMul hv hX, Pi.zero_apply,
      resD_eq_zero_iff (by simpa using vecMul_mem_lattice hv hX b)]
    exact hvX b
  have h1 := congrFun (vecMul_injective_of_isUnit hu h0) a
  exact (resD_eq_zero_iff (hv a)).mp h1

/-- One step of the lattice bootstrap: if `v ∈ (𝔭_D^k)^m` and `v X ∈ (𝔭_D^{k+1})^m` then
`v ∈ (𝔭_D^{k+1})^m`. -/
theorem mem_lattice_succ_of_vecMul {X : Matrix (Fin m) (Fin m) D}
    (hX : X ∈ matLattice K D m 0) (hu : IsUnit (matResidue K D m 0 X)) {v : Fin m → D} {k : ℤ}
    (hv : ∀ a, v a ∈ lattice K D k) (hvX : ∀ b, (v ᵥ* X) b ∈ lattice K D (k + 1)) (a : Fin m) :
    v a ∈ lattice K D (k + 1) := by
  let w : Fin m → D := fun a => uniformizer K D ^ (-k) * v a
  have hw : ∀ a, w a ∈ lattice K D 0 := fun a =>
    (uniformizer_zpow_neg_mul_mem_lattice_iff k 0 (v a)).mpr (by rw [add_zero]; exact hv a)
  have hwX : ∀ b, (w ᵥ* X) b ∈ lattice K D 1 := fun b => by
    have : (w ᵥ* X) b = uniformizer K D ^ (-k) * (v ᵥ* X) b := by
      simp only [w, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
    rw [this]
    exact (uniformizer_zpow_neg_mul_mem_lattice_iff k 1 _).mpr (hvX b)
  exact (uniformizer_zpow_neg_mul_mem_lattice_iff k 1 (v a)).mp
    (mem_lattice_one_of_vecMul hX hu hw hwX a)

theorem mem_lattice_of_vecMul {X : Matrix (Fin m) (Fin m) D}
    (hX : X ∈ matLattice K D m 0) (hu : IsUnit (matResidue K D m 0 X)) {v : Fin m → D}
    {k j : ℤ} (hkj : k ≤ j) (hv : ∀ a, v a ∈ lattice K D k)
    (hvX : ∀ b, (v ᵥ* X) b ∈ lattice K D j) (a : Fin m) : v a ∈ lattice K D j := by
  have key : ∀ n : ℕ, k + n ≤ j → ∀ a, v a ∈ lattice K D (k + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using hv
    | succ n ih =>
      intro hij
      have h := mem_lattice_succ_of_vecMul hX hu (ih (by omega))
        (fun b => lattice_antitone (by push_cast at hij ⊢; omega) (hvX b))
      push_cast
      simpa [add_assoc] using h
  have := key (j - k).toNat (by omega) a
  rwa [show k + ((j - k).toNat : ℤ) = j by omega] at this

theorem exists_forall_mem_lattice (v : Fin m → D) : ∃ k : ℤ, ∀ a, v a ∈ lattice K D k := by
  classical
  obtain ⟨k, hk⟩ := Finite.exists_ge
    (fun a : Fin m => if v a = 0 then (0 : ℤ) else ordD K D (v a))
  refine ⟨k, fun a => ?_⟩
  by_cases ha : v a = 0
  · rw [ha]
    exact (lattice K D k).zero_mem
  · rw [mem_lattice_iff_of_ne_zero ha]
    simpa [ha] using hk a

theorem eq_zero_of_forall_mem_lattice {x : D} (h : ∀ j, x ∈ lattice K D j) : x = 0 := by
  by_contra hx
  have := (mem_lattice_iff_of_ne_zero hx).mp (h (ordD K D x + 1))
  omega

/-- **Integral matrices with invertible reduction.** If `X ∈ M_m(𝒪_D)` has invertible reduction
in `M_m(k_D)`, then `X` is invertible and `X⁻¹ ∈ M_m(𝒪_D)`. -/
theorem exists_unit_of_isUnit_matResidue {X : Matrix (Fin m) (Fin m) D}
    (hX : X ∈ matLattice K D m 0) (hu : IsUnit (matResidue K D m 0 X)) :
    ∃ g : (Matrix (Fin m) (Fin m) D)ˣ, (g : Matrix (Fin m) (Fin m) D) = X ∧
      ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) ∈ matLattice K D m 0 := by
  have hinj : Function.Injective fun v : Fin m → D => v ᵥ* X := by
    intro v w hvw
    have h0 : (v - w) ᵥ* X = 0 := by
      rw [sub_vecMul]
      exact sub_eq_zero.mpr hvw
    funext a
    rw [← sub_eq_zero]
    change (v - w) a = 0
    obtain ⟨k, hk⟩ := exists_forall_mem_lattice (K := K) (v - w)
    refine eq_zero_of_forall_mem_lattice (K := K) fun j => ?_
    have := mem_lattice_of_vecMul hX hu (le_max_left k j) hk
      (fun b => by rw [h0]; exact (lattice K D _).zero_mem) a
    exact lattice_antitone (le_max_right k j) this
  have : IsArtinianRing (Matrix (Fin m) (Fin m) D) :=
    IsArtinianRing.of_finite K (Matrix (Fin m) (Fin m) D)
  have hU : IsUnit X :=
    IsArtinianRing.isUnit_iff_isRightRegular.mpr (isRightRegular_iff_vecMul_injective.mpr hinj)
  refine ⟨hU.unit, rfl, fun a b => ?_⟩
  let y : Fin m → D := ((hU.unit⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) a
  have hyX : y ᵥ* X = (1 : Matrix (Fin m) (Fin m) D) a := by
    have h1 : ((hU.unit⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * X = 1 := by
      have h2 := hU.unit.inv_mul
      rwa [IsUnit.unit_spec] at h2
    funext c
    rw [← h1]
    rfl
  obtain ⟨k, hk⟩ := exists_forall_mem_lattice (K := K) y
  exact mem_lattice_of_vecMul hX hu (min_le_right k 0)
    (fun c => lattice_antitone (min_le_left k 0) (hk c))
    (fun c => by rw [hyX]; exact one_mem_matLattice_zero a c) b

end Units

section Parahoric

theorem stdExp_eq_ite {s : ℤ} (hs0 : 0 ≤ s) (hsm : s < m) (a : Fin m) :
    stdExp m s a = if s + a < m then 0 else 1 := by
  split_ifs with h
  · exact stdExp_eq_zero hs0 h
  · exact stdExp_eq_one (by omega) (by omega)

/-- For `t ⊆ {0, …, m-1}`, every matrix with entries in `𝔭_D` lies in `𝔄_t`. -/
theorem mem_parahoricOrder_of_mem_matLattice_one {t : Finset ℤ}
    (ht : ∀ s ∈ t, 0 ≤ s ∧ s < m) {X : Matrix (Fin m) (Fin m) D}
    (hX : X ∈ matLattice K D m 1) : X ∈ parahoricOrder K D m t := by
  rw [mem_parahoricOrder_iff_entries]
  intro s hs a b
  refine lattice_antitone ?_ (hX a b)
  rw [stdExp_eq_ite (ht s hs).1 (ht s hs).2, stdExp_eq_ite (ht s hs).1 (ht s hs).2]
  split_ifs <;> norm_num

/-- **Entrywise description by reduction.** For `0 ∈ t ⊆ {0, …, m-1}`, `X ∈ 𝔄_t` iff
`X ∈ M_m(𝒪_D)` and the reduction of `X` vanishes at `(a, b)` whenever `b + s < m ≤ a + s`
for some `s ∈ t`. -/
theorem mem_parahoricOrder_iff_matResidue {t : Finset ℤ} (ht : ∀ s ∈ t, 0 ≤ s ∧ s < m)
    (h0 : 0 ∈ t) {X : Matrix (Fin m) (Fin m) D} :
    X ∈ parahoricOrder K D m t ↔ X ∈ matLattice K D m 0 ∧
      ∀ s ∈ t, ∀ a b : Fin m, (b : ℤ) + s < m → (m : ℤ) ≤ a + s →
        matResidue K D m 0 X a b = 0 := by
  rw [mem_parahoricOrder_iff_entries]
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun s hs a b hb ha => ?_⟩
    · simpa [stdExp_zero] using h 0 h0 a b
    · have hab := h s hs a b
      have e1 : ¬ (s + ((a : ℕ) : ℤ) < m) := by omega
      have e2 : s + ((b : ℕ) : ℤ) < m := by omega
      rw [stdExp_eq_ite (ht s hs).1 (ht s hs).2, stdExp_eq_ite (ht s hs).1 (ht s hs).2] at hab
      simp only [e1, e2, ↓reduceIte] at hab
      have h00 : X a b ∈ lattice K D 0 := by simpa [stdExp_zero] using h 0 h0 a b
      rw [matResidue_zero_apply, resD_eq_zero_iff h00]
      simpa using hab
  · rintro ⟨hX, hres⟩ s hs a b
    rw [stdExp_eq_ite (ht s hs).1 (ht s hs).2, stdExp_eq_ite (ht s hs).1 (ht s hs).2]
    by_cases hab : (b : ℤ) + s < m ∧ (m : ℤ) ≤ a + s
    · have e1 : ¬ (s + ((a : ℕ) : ℤ) < m) := by omega
      have e2 : s + ((b : ℕ) : ℤ) < m := by omega
      simp only [e1, e2, ↓reduceIte]
      have := hres s hs a b hab.1 hab.2
      rw [matResidue_zero_apply, resD_eq_zero_iff (hX a b)] at this
      simpa using this
    · refine lattice_antitone ?_ (hX a b)
      split_ifs <;> omega

variable (K D m) in
/-- For a finite set `t` of integers, the invertible residue matrices vanishing at `(a, b)`
whenever `b + s < m ≤ a + s` for some `s ∈ t`. For `0 ∈ t ⊆ [0, m)` this is the reduction of the
parahoric subgroup `P_t` (`exists_mem_parahoricUnits_iff`); for other `t` it need not be. -/
def residuePattern (t : Finset ℤ) : Set (Matrix (Fin m) (Fin m) (residue K D)) :=
  {M | IsUnit M ∧ ∀ s ∈ t, ∀ a b : Fin m, (b : ℤ) + s < m → (m : ℤ) ≤ a + s → M a b = 0}

/-- **Parahoric subgroups by reduction.** For `0 ∈ t ⊆ {0, …, m-1}`, a matrix is (the value of)
an element of `P_t` iff it lies in `M_m(𝒪_D)` and its reduction lies in `residuePattern t`. -/
theorem exists_mem_parahoricUnits_iff {t : Finset ℤ} (ht : ∀ s ∈ t, 0 ≤ s ∧ s < m)
    (h0 : 0 ∈ t) (X : Matrix (Fin m) (Fin m) D) :
    (∃ g ∈ parahoricUnits K D m t, (g : Matrix (Fin m) (Fin m) D) = X) ↔
      X ∈ matLattice K D m 0 ∧ matResidue K D m 0 X ∈ residuePattern K D m t := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_parahoricUnits_iff, mem_parahoricOrder_iff_matResidue ht h0,
      mem_parahoricOrder_iff_matResidue ht h0] at hg
    obtain ⟨⟨hg1, hg2⟩, hgi, -⟩ := hg
    refine ⟨hg1, ⟨⟨matResidue K D m 0 g, matResidue K D m 0 ↑g⁻¹, ?_, ?_⟩, rfl⟩, hg2⟩
    · rw [← matResidue_zero_mul hg1 hgi, Units.mul_inv, matResidue_zero_one]
    · rw [← matResidue_zero_mul hgi hg1, Units.inv_mul, matResidue_zero_one]
  · rintro ⟨hX, hu, hpat⟩
    obtain ⟨g, rfl, hgi⟩ := exists_unit_of_isUnit_matResidue hX hu
    have hg : (g : Matrix (Fin m) (Fin m) D) ∈ parahoricOrder K D m t :=
      (mem_parahoricOrder_iff_matResidue ht h0).mpr ⟨hX, hpat⟩
    refine ⟨g, mem_parahoricUnits_iff.mpr ⟨hg, ?_⟩, rfl⟩
    -- the reduction of `g` has finite order `N`, so `g^N - 1 ∈ M_m(𝔭_D)`
    let u := hu.unit
    have hN : 0 < orderOf u := orderOf_pos u
    set N := orderOf u
    have huN : matResidue K D m 0 (g : Matrix (Fin m) (Fin m) D) ^ N = 1 := by
      have := congrArg Units.val (pow_orderOf_eq_one u)
      rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
    have hZ : (g : Matrix (Fin m) (Fin m) D) ^ N - 1 ∈ matLattice K D m (0 + 1) := by
      rw [← matResidue_eq_iff (pow_mem_matLattice_zero hX N) one_mem_matLattice_zero,
        matResidue_zero_pow hX, huN, matResidue_zero_one]
    have hinv : ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) =
        (g : Matrix (Fin m) (Fin m) D) ^ (N - 1) -
          ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) *
            ((g : Matrix (Fin m) (Fin m) D) ^ N - 1) := by
      have hp : ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) *
          (g : Matrix (Fin m) (Fin m) D) ^ N = (g : Matrix (Fin m) (Fin m) D) ^ (N - 1) := by
        conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one, ← mul_assoc,
          Units.inv_mul, one_mul]
      rw [mul_sub, mul_one, hp, sub_sub_cancel]
    rw [hinv]
    refine sub_mem (Subring.pow_mem _ hg _) (mem_parahoricOrder_of_mem_matLattice_one ht ?_)
    simpa using mul_mem_matLattice hgi hZ

end Parahoric

end Langlands.HarmonicAnalysis.EulerPoincare
