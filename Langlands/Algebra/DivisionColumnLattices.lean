import Langlands.Algebra.DivisionMatrixReduction
import Langlands.Algebra.LocalDivisionUniformizer
import Langlands.Algebra.FlagBasis

/-! # Lattices of column vectors over a local division algebra

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K` with valuation ring `𝒪`, maximal ideal `𝔭 = lattice K D 1` and a uniformizer `ϖ`, and
`V = D^m` the space of column vectors, on which matrices act on the left and `D` acts on the
right. This module introduces

* the standard lattices `Λ_s = {v | v a ∈ 𝔭^⌊(s + a)/m⌋}` for `s : ℤ` (`stdLattice`); they
  decrease with `s`, `Λ_s ϖ^k = Λ_{s + m k}`, and `Λ_s` is the image of `Λ_0 = 𝒪^m` under the
  diagonal matrix `δ_s = diag(ϖ^⌊(s + a)/m⌋)` (`stdDiag`);
* for an additive subgroup `M` with `Λ_m ≤ M ≤ Λ_0` stable under right multiplication by `𝒪`,
  its residue space: the image of `M` in `Λ_0 / Λ_m = k_D^m` (`residueSpace`). Such an `M` is
  the full preimage of its residue space (`mem_of_residue_mem`), and the residue space of `Λ_s`
  for `0 ≤ s ≤ m` is spanned by the first `m - s` standard basis vectors.

The main result, `exists_integral_flag_of_isChain`, is the lattice form of the existence of a
basis adapted to a chain of subspaces: for a finite chain of right `𝒪`-stable subgroups `M`
with `Λ_m ≤ M ≤ Λ_0` there is an invertible matrix `x` with `x Λ_0 = Λ_0` such that every
member of the chain is `x Λ_s` for some `0 ≤ s ≤ m`. It combines a basis of `k_D^m` adapted to
the chain of residue spaces (`exists_basis_flag_of_isChain`) with the invertibility of integral
matrices with invertible reduction (`isUnit_of_isUnit_map_residueMap`).
-/

noncomputable section

open Matrix ValuativeRel Module

namespace Langlands.CentralDivision

universe u

/-! ### Exponents -/

/-- The exponent `⌊(s + a) / m⌋` of the coordinate `a` of the standard lattice `Λ_s`. -/
def stdExp (m : ℕ) (s : ℤ) (a : Fin m) : ℤ := (s + a) / m

theorem ediv_eq_of_le_of_lt {x q c : ℤ} (hc : 0 < c) (h1 : q * c ≤ x) (h2 : x < (q + 1) * c) :
    x / c = q := by
  have h3 := (Int.le_ediv_iff_mul_le hc).mpr h1
  have h4 := (Int.ediv_lt_iff_lt_mul hc).mpr h2
  omega

theorem stdExp_mono {m : ℕ} {s t : ℤ} (h : s ≤ t) (a : Fin m) : stdExp m s a ≤ stdExp m t a := by
  have hm : (0 : ℤ) < m := by exact_mod_cast a.pos
  exact Int.ediv_le_ediv hm (by omega)

theorem stdExp_add_mul {m : ℕ} (s k : ℤ) (a : Fin m) :
    stdExp m (s + m * k) a = stdExp m s a + k := by
  have hm : (m : ℤ) ≠ 0 := by have : (0 : ℤ) < m := by exact_mod_cast a.pos
                              omega
  unfold stdExp
  rw [show s + m * k + (a : ℤ) = (s + a) + k * m by ring, Int.add_mul_ediv_right _ _ hm]

theorem stdExp_eq_zero {m : ℕ} {s : ℤ} {a : Fin m} (hs : 0 ≤ s) (h : s + a < m) :
    stdExp m s a = 0 := by
  have hm : (0 : ℤ) < m := by exact_mod_cast a.pos
  exact ediv_eq_of_le_of_lt hm (by simp; omega) (by simpa using h)

theorem stdExp_eq_one {m : ℕ} {s : ℤ} {a : Fin m} (h1 : (m : ℤ) ≤ s + a)
    (h2 : s + a < 2 * m) : stdExp m s a = 1 := by
  have hm : (0 : ℤ) < m := by exact_mod_cast a.pos
  exact ediv_eq_of_le_of_lt hm (by simpa using h1) (by norm_num; omega)

theorem stdExp_zero {m : ℕ} (a : Fin m) : stdExp m 0 a = 0 :=
  stdExp_eq_zero le_rfl (by simp)

theorem stdExp_mul {m : ℕ} (k : ℤ) (a : Fin m) : stdExp m (m * k) a = k := by
  have := stdExp_add_mul 0 k a
  rwa [zero_add, stdExp_zero, zero_add] at this

theorem stdExp_self {m : ℕ} (a : Fin m) : stdExp m m a = 1 := by
  simpa using stdExp_mul (m := m) 1 a

/-- **Hermite's identity** `∑_{a < m} ⌊(s + a)/m⌋ = s` for `m > 0`. -/
theorem sum_stdExp {m : ℕ} (hm : 0 < m) (s : ℤ) : ∑ a : Fin m, stdExp m s a = s := by
  have hm' : (m : ℤ) ≠ 0 := by omega
  let f : ℤ → ℕ → ℤ := fun s i => (s + i) / m
  have hsum : ∀ s, ∑ a : Fin m, stdExp m s a = ∑ i ∈ Finset.range m, f s i := fun s =>
    Fin.sum_univ_eq_sum_range (f s) m
  have hstep : ∀ s, ∑ i ∈ Finset.range m, f (s + 1) i = ∑ i ∈ Finset.range m, f s i + 1 := by
    intro s
    have h1 := Finset.sum_range_succ' (f s) m
    have h2 := Finset.sum_range_succ (f s) m
    have h3 : ∀ i : ℕ, f (s + 1) i = f s (i + 1) := by
      intro i
      simp only [f]
      congr 1
      push_cast
      ring
    have h4 : f s m = f s 0 + 1 := by
      simp only [f]
      rw [show s + ((m : ℕ) : ℤ) = s + 1 * m by ring, Int.add_mul_ediv_right _ _ hm']
      simp
    simp only [h3]
    linarith
  have h0 : ∑ i ∈ Finset.range m, f 0 i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [f, zero_add]
    exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hi')
  rw [hsum]
  induction s using Int.induction_on with
  | zero => exact h0
  | succ k ih => rw [hstep, ih]
  | pred k ih =>
    have := hstep (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at this
    linarith

variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] (m : ℕ)

/-! ### Standard lattices and the actions on subgroups -/

/-- The standard lattice `Λ_s` of column vectors `v` with `v a ∈ 𝔭^⌊(s + a)/m⌋`. -/
def stdLattice (s : ℤ) : AddSubgroup (Fin m → D) :=
  AddSubgroup.pi Set.univ fun a => lattice K D (stdExp m s a)

variable {D} in
/-- Right multiplication of column vectors by `c : D`, as an additive map. -/
def rmulHom (c : D) : (Fin m → D) →+ (Fin m → D) where
  toFun v a := v a * c
  map_zero' := by funext a; simp
  map_add' v w := by funext a; simp [add_mul]

variable {D} in
/-- Left multiplication of column vectors by a matrix, as an additive map. -/
def mulVecHom (g : Matrix (Fin m) (Fin m) D) : (Fin m → D) →+ (Fin m → D) where
  toFun := g.mulVec
  map_zero' := mulVec_zero g
  map_add' := mulVec_add g

/-- A subgroup of `D^m` is right integral when it is stable under right multiplication by
the valuation ring `𝒪 = lattice K D 0`. -/
def IsRightIntegral (L : AddSubgroup (Fin m → D)) : Prop :=
  ∀ c ∈ lattice K D 0, ∀ v ∈ L, rmulHom m c v ∈ L

variable {D} in
/-- The image `g L` of a subgroup under a matrix. -/
def latMap (g : Matrix (Fin m) (Fin m) D) (L : AddSubgroup (Fin m → D)) :
    AddSubgroup (Fin m → D) :=
  L.map (mulVecHom m g)

variable {D} in
/-- The image `L c` of a subgroup under right multiplication by `c`. -/
def rmulLat (L : AddSubgroup (Fin m → D)) (c : D) : AddSubgroup (Fin m → D) :=
  L.map (rmulHom m c)

variable {K D m}

@[simp]
theorem rmulHom_apply (c : D) (v : Fin m → D) (a : Fin m) : rmulHom m c v a = v a * c := rfl

@[simp]
theorem mulVecHom_apply (g : Matrix (Fin m) (Fin m) D) (v : Fin m → D) :
    mulVecHom m g v = g *ᵥ v := rfl

theorem mem_stdLattice {s : ℤ} {v : Fin m → D} :
    v ∈ stdLattice K D m s ↔ ∀ a, v a ∈ lattice K D (stdExp m s a) := by
  simp [stdLattice, AddSubgroup.mem_pi]

theorem stdLattice_antitone {s t : ℤ} (h : s ≤ t) : stdLattice K D m t ≤ stdLattice K D m s :=
  fun _ hv => mem_stdLattice.mpr fun a => lattice_antitone (stdExp_mono h a) (mem_stdLattice.mp hv a)

theorem mem_stdLattice_mul {k : ℤ} {v : Fin m → D} :
    v ∈ stdLattice K D m (m * k) ↔ ∀ a, v a ∈ lattice K D k := by
  simp only [mem_stdLattice, stdExp_mul]

theorem isRightIntegral_stdLattice (s : ℤ) : IsRightIntegral K D m (stdLattice K D m s) := by
  intro c hc v hv
  rw [mem_stdLattice] at hv ⊢
  intro a
  simpa using mul_mem_lattice (hv a) hc

theorem mulVec_rmulHom (g : Matrix (Fin m) (Fin m) D) (c : D) (v : Fin m → D) :
    g *ᵥ rmulHom m c v = rmulHom m c (g *ᵥ v) := by
  funext a
  simp only [rmulHom_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem mem_latMap {g : Matrix (Fin m) (Fin m) D} {L : AddSubgroup (Fin m → D)}
    {u : Fin m → D} : u ∈ latMap m g L ↔ ∃ v ∈ L, g *ᵥ v = u := by
  simp [latMap]

theorem latMap_mul (g h : Matrix (Fin m) (Fin m) D) (L : AddSubgroup (Fin m → D)) :
    latMap m (g * h) L = latMap m g (latMap m h L) := by
  simp only [latMap, AddSubgroup.map_map]
  congr 1
  refine AddMonoidHom.ext fun v => ?_
  simp [mulVec_mulVec]

theorem latMap_one (L : AddSubgroup (Fin m → D)) : latMap m 1 L = L := by
  ext u
  simp [mem_latMap]

theorem latMap_mono (g : Matrix (Fin m) (Fin m) D) {L L' : AddSubgroup (Fin m → D)}
    (h : L ≤ L') : latMap m g L ≤ latMap m g L' :=
  AddSubgroup.map_mono h

theorem latMap_inv_latMap (g : (Matrix (Fin m) (Fin m) D)ˣ) (L : AddSubgroup (Fin m → D)) :
    latMap m ↑g⁻¹ (latMap m ↑g L) = L := by
  rw [← latMap_mul, Units.inv_mul, latMap_one]

theorem latMap_latMap_inv (g : (Matrix (Fin m) (Fin m) D)ˣ) (L : AddSubgroup (Fin m → D)) :
    latMap m ↑g (latMap m ↑g⁻¹ L) = L := by
  rw [← latMap_mul, Units.mul_inv, latMap_one]

theorem isRightIntegral_latMap (g : Matrix (Fin m) (Fin m) D) {L : AddSubgroup (Fin m → D)}
    (hL : IsRightIntegral K D m L) : IsRightIntegral K D m (latMap m g L) := by
  intro c hc u hu
  obtain ⟨v, hv, rfl⟩ := mem_latMap.mp hu
  exact mem_latMap.mpr ⟨_, hL c hc v hv, mulVec_rmulHom g c v⟩

theorem latMap_rmulLat (g : Matrix (Fin m) (Fin m) D) (L : AddSubgroup (Fin m → D)) (c : D) :
    latMap m g (rmulLat m L c) = rmulLat m (latMap m g L) c := by
  simp only [latMap, rmulLat, AddSubgroup.map_map]
  congr 1
  refine AddMonoidHom.ext fun v => ?_
  simp [mulVec_rmulHom]

theorem mem_rmulLat {L : AddSubgroup (Fin m → D)} {u : Fin m → D} {c : D} :
    u ∈ rmulLat m L c ↔ ∃ v ∈ L, rmulHom m c v = u := by
  simp [rmulLat]

/-- Right multiplication by `ϖ ^ k` maps `Λ_s` onto `Λ_{s + m k}`. -/
theorem rmulLat_stdLattice (s k : ℤ) :
    rmulLat m (stdLattice K D m s) (uniformizer K D ^ k) = stdLattice K D m (s + m * k) := by
  ext u
  rw [mem_rmulLat, mem_stdLattice]
  constructor
  · rintro ⟨v, hv, rfl⟩ a
    rw [stdExp_add_mul, rmulHom_apply, mul_uniformizer_zpow_mem_lattice_iff]
    exact mem_stdLattice.mp hv a
  · intro hu
    refine ⟨rmulHom m (uniformizer K D ^ (-k)) u, mem_stdLattice.mpr fun a => ?_, ?_⟩
    · have := hu a
      rw [stdExp_add_mul, ← mul_uniformizer_zpow_mem_lattice_iff (-k),
        show stdExp m s a + k + -k = stdExp m s a by ring] at this
      exact this
    · funext a
      simp [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero k (uniformizer_ne_zero K D))]

/-! ### The diagonal matrices `δ_s` -/

variable (K D m) in
/-- The invertible diagonal matrix `δ_s = diag(ϖ^⌊(s + a)/m⌋)`, with `δ_s Λ_0 = Λ_s`. -/
def stdDiag (s : ℤ) : (Matrix (Fin m) (Fin m) D)ˣ where
  val := diagonal fun a => uniformizer K D ^ stdExp m s a
  inv := diagonal fun a => uniformizer K D ^ (-stdExp m s a)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← zpow_add₀ (uniformizer_ne_zero K D), add_neg_cancel, zpow_zero]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    rw [← zpow_add₀ (uniformizer_ne_zero K D), neg_add_cancel, zpow_zero]

/-- `δ_s Λ_0 = Λ_s`. -/
theorem latMap_stdDiag (s : ℤ) :
    latMap m ↑(stdDiag K D m s) (stdLattice K D m 0) = stdLattice K D m s := by
  ext u
  rw [mem_latMap]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine mem_stdLattice.mpr fun a => ?_
    have := (uniformizer_zpow_mul_mem_lattice_iff (stdExp m s a) 0 (v a)).mpr
      (by simpa [stdExp_zero] using mem_stdLattice.mp hv a)
    rw [zero_add] at this
    simpa [stdDiag, mulVec_diagonal] using this
  · intro hu
    refine ⟨fun a => uniformizer K D ^ (-stdExp m s a) * u a, mem_stdLattice.mpr fun a => ?_, ?_⟩
    · rw [stdExp_zero]
      have := (uniformizer_zpow_mul_mem_lattice_iff (-stdExp m s a) (stdExp m s a) (u a)).mpr
        (mem_stdLattice.mp hu a)
      rwa [add_neg_cancel] at this
    · funext a
      simp [stdDiag, mulVec_diagonal, ← mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero _ (uniformizer_ne_zero K D))]

/-! ### Residue spaces -/

section Residue

attribute [local instance] localDivisionResidueField

variable (K D m) in
/-- The residue space of a right integral subgroup `M`: the reductions of the integral vectors
of `M`, a subspace of `k_D^m`. -/
def residueSpace (M : AddSubgroup (Fin m → D)) (hM : IsRightIntegral K D m M) :
    Submodule (residue K D) (Fin m → residue K D) where
  carrier := {w | ∃ v : Fin m → integers K D, (fun a => (v a : D)) ∈ M ∧
    (fun a => residueMap K D (v a)) = w}
  zero_mem' := ⟨0, by convert M.zero_mem using 1, by funext a; simp⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
    exact ⟨v + v', by convert M.add_mem hv hv' using 1, by funext a; simp⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨c', rfl⟩ := residueMap_surjective (K := K) (D := D) c
    refine ⟨fun a => v a * c', hM (c' : D) (mem_lattice_zero_iff_le_one.mpr c'.2) _ hv, ?_⟩
    funext a
    simp [mul_comm]

theorem mem_residueSpace {M : AddSubgroup (Fin m → D)} {hM : IsRightIntegral K D m M}
    {w : Fin m → residue K D} :
    w ∈ residueSpace K D m M hM ↔ ∃ v : Fin m → integers K D, (fun a => (v a : D)) ∈ M ∧
      (fun a => residueMap K D (v a)) = w := Iff.rfl

theorem residueSpace_mono {M M' : AddSubgroup (Fin m → D)} (hM : IsRightIntegral K D m M)
    (hM' : IsRightIntegral K D m M') (h : M ≤ M') :
    residueSpace K D m M hM ≤ residueSpace K D m M' hM' := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, h hv, rfl⟩

/-- A right integral subgroup containing `Λ_m` contains every integral vector whose reduction
lies in its residue space. -/
theorem mem_of_residue_mem {M : AddSubgroup (Fin m → D)} (hM : IsRightIntegral K D m M)
    (hm : stdLattice K D m m ≤ M) (v : Fin m → integers K D)
    (hv : (fun a => residueMap K D (v a)) ∈ residueSpace K D m M hM) :
    (fun a => (v a : D)) ∈ M := by
  obtain ⟨v', hv'M, hv'⟩ := hv
  have hdiff : (fun a => (v a : D)) - (fun a => (v' a : D)) ∈ stdLattice K D m m := by
    refine mem_stdLattice.mpr fun a => ?_
    rw [stdExp_self, mem_lattice_one_iff_lt_one]
    have h := (DivisionValuation.reduction_eq_iff _ (v a) (v' a)).mp (congrFun hv' a).symm
    simpa using h
  have := M.add_mem hv'M (hm hdiff)
  simpa using this

/-- The residue space of `Λ_{m-k}` (`k ≤ m`) consists of the vectors supported on the first `k`
coordinates. -/
theorem mem_residueSpace_stdLattice {k : ℕ} (hk : k ≤ m) {w : Fin m → residue K D} :
    w ∈ residueSpace K D m (stdLattice K D m ((m : ℤ) - k))
        (isRightIntegral_stdLattice _) ↔ ∀ a : Fin m, k ≤ (a : ℕ) → w a = 0 := by
  have hexp : ∀ a : Fin m, stdExp m ((m : ℤ) - k) a = if k ≤ (a : ℕ) then 1 else 0 := by
    intro a
    have ha := a.isLt
    split_ifs with h
    · exact stdExp_eq_one (by omega) (by omega)
    · exact stdExp_eq_zero (by omega) (by omega)
  constructor
  · rintro ⟨v, hv, rfl⟩ a ha
    have := mem_stdLattice.mp hv a
    simp only [hexp, ha, ↓reduceIte] at this
    rw [mem_lattice_one_iff_lt_one] at this
    exact (residueMap_eq_zero_iff _).mpr this
  · intro hw
    let v : Fin m → integers K D := fun a =>
      Function.surjInv (residueMap_surjective (K := K) (D := D)) (w a)
    have hv : ∀ a, residueMap K D (v a) = w a := fun a =>
      Function.surjInv_eq (residueMap_surjective (K := K) (D := D)) (w a)
    refine ⟨v, mem_stdLattice.mpr fun a => ?_, funext hv⟩
    rw [hexp]
    split_ifs with h
    · rw [mem_lattice_one_iff_lt_one, ← residueMap_eq_zero_iff, hv, hw a h]
    · exact mem_lattice_zero_iff_le_one.mpr (v a).2

/-- The residue space of `Λ_{m-k}` is the `k`-th flag of the standard basis. -/
theorem residueSpace_stdLattice (k : Fin (m + 1)) :
    residueSpace K D m (stdLattice K D m ((m : ℤ) - (k : ℕ))) (isRightIntegral_stdLattice _) =
      (Pi.basisFun (residue K D) (Fin m)).flag k := by
  ext w
  rw [mem_residueSpace_stdLattice (Nat.lt_succ_iff.mp k.isLt), Basis.mem_flag_iff_repr_eq_zero]
  simp only [Pi.basisFun_repr]
  constructor
  · intro h i hi
    exact h i (by simpa [Fin.le_iff_val_le_val] using hi)
  · intro h a ha
    exact h a (by simpa [Fin.le_iff_val_le_val] using ha)

/-- Matrices with entries in `𝒪` act on integral vectors compatibly with the inclusion. -/
theorem map_val_mulVec (y : Matrix (Fin m) (Fin m) (integers K D)) (v : Fin m → integers K D) :
    y.map Subtype.val *ᵥ (fun a => (v a : D)) = fun a => ((y *ᵥ v) a : D) := by
  funext a
  exact (RingHom.map_mulVec (integers K D).subtype y v a).symm

/-- Matrices with entries in `𝒪` act on integral vectors compatibly with the reduction. -/
theorem map_residueMap_mulVec (y : Matrix (Fin m) (Fin m) (integers K D))
    (v : Fin m → integers K D) :
    y.map (residueMap K D) *ᵥ (fun a => residueMap K D (v a)) =
      fun a => residueMap K D ((y *ᵥ v) a) := by
  funext a
  exact (RingHom.map_mulVec (residueMap K D) y v a).symm

/-- **Lifting along the reduction.** Let `M` and `N` be right integral with
`Λ_m ≤ M, N ≤ Λ_0`, and `x` an invertible matrix over `𝒪` whose reduction maps the residue
space of `N` onto that of `M`. Then `x N = M`. -/
theorem eq_latMap_of_residueSpace_eq (x : (Matrix (Fin m) (Fin m) (integers K D))ˣ)
    {M N : AddSubgroup (Fin m → D)} (hM : IsRightIntegral K D m M)
    (hMm : stdLattice K D m m ≤ M) (hM0 : M ≤ stdLattice K D m 0)
    (hN : IsRightIntegral K D m N) (hNm : stdLattice K D m m ≤ N) (hN0 : N ≤ stdLattice K D m 0)
    (h : residueSpace K D m M hM =
      (residueSpace K D m N hN).map ((x : Matrix _ _ (integers K D)).map (residueMap K D)).mulVecLin) :
    M = latMap m ((x : Matrix _ _ (integers K D)).map Subtype.val) N := by
  have hint : ∀ u ∈ stdLattice K D m 0, ∃ ui : Fin m → integers K D, (fun a => (ui a : D)) = u := by
    intro u hu
    refine ⟨fun a => ⟨u a, mem_lattice_zero_iff_le_one.mp ?_⟩, rfl⟩
    simpa [stdExp_zero] using mem_stdLattice.mp hu a
  have hmapinv : ∀ y z : Matrix (Fin m) (Fin m) (integers K D), y * z = 1 →
      ∀ w, y.map (residueMap K D) *ᵥ (z.map (residueMap K D) *ᵥ w) = w := by
    intro y z hyz w
    rw [mulVec_mulVec, ← Matrix.map_mul, hyz, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec]
  apply le_antisymm
  · intro u hu
    obtain ⟨ui, rfl⟩ := hint u (hM0 hu)
    have hres : (fun a => residueMap K D (ui a)) ∈ residueSpace K D m M hM := ⟨ui, hu, rfl⟩
    rw [h] at hres
    obtain ⟨w, hw, hxw⟩ := hres
    simp only [mulVecLin_apply] at hxw
    -- the reduction of `x⁻¹ ui` is `w`
    have hw' : (fun a => residueMap K D (((↑x⁻¹ : Matrix _ _ (integers K D)) *ᵥ ui) a)) = w := by
      rw [← map_residueMap_mulVec, ← hxw, hmapinv _ _ x.inv_mul]
    rw [← hw'] at hw
    have hvN := mem_of_residue_mem hN hNm _ hw
    refine mem_latMap.mpr ⟨_, hvN, ?_⟩
    rw [map_val_mulVec, mulVec_mulVec, x.mul_inv, one_mulVec]
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := mem_latMap.mp hu
    obtain ⟨vi, rfl⟩ := hint v (hN0 hv)
    rw [map_val_mulVec]
    refine mem_of_residue_mem hM hMm _ ?_
    rw [h, ← map_residueMap_mulVec]
    exact Submodule.mem_map_of_mem ⟨vi, hv, rfl⟩

/-- **Adapted integral bases for chains between `Λ_m` and `Λ_0`.** For a finite chain of right
integral subgroups `M` with `Λ_m ≤ M ≤ Λ_0` there is an invertible matrix `x` with
`x Λ_0 = Λ_0` such that each `M` is `x Λ_s` for some `0 ≤ s ≤ m`. -/
theorem exists_integral_flag_of_isChain (𝓜 : Finset (AddSubgroup (Fin m → D)))
    (hM : ∀ M ∈ 𝓜, IsRightIntegral K D m M ∧ stdLattice K D m m ≤ M ∧ M ≤ stdLattice K D m 0)
    (hchain : IsChain (· ≤ ·) (𝓜 : Set (AddSubgroup (Fin m → D)))) :
    ∃ x : (Matrix (Fin m) (Fin m) D)ˣ, latMap m ↑x (stdLattice K D m 0) = stdLattice K D m 0 ∧
      ∀ M ∈ 𝓜, ∃ s : ℕ, s ≤ m ∧ M = latMap m ↑x (stdLattice K D m s) := by
  classical
  let W : AddSubgroup (Fin m → D) → Submodule (residue K D) (Fin m → residue K D) := fun M =>
    if hM : IsRightIntegral K D m M then residueSpace K D m M hM else ⊥
  have hW : ∀ M (hM : IsRightIntegral K D m M), W M = residueSpace K D m M hM := fun M hM => by
    simp only [W, hM, ↓reduceDIte]
  have hchainW : IsChain (· ≤ ·) ((𝓜.image W : Finset _) : Set (Submodule (residue K D)
      (Fin m → residue K D))) := by
    intro A hA B hB _
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
    obtain ⟨M, hMmem, rfl⟩ := hA
    obtain ⟨M', hM'mem, rfl⟩ := hB
    rw [hW M (hM M hMmem).1, hW M' (hM M' hM'mem).1]
    rcases eq_or_ne M M' with rfl | hne
    · exact Or.inl le_rfl
    rcases hchain hMmem hM'mem hne with h | h
    · exact Or.inl (residueSpace_mono _ _ h)
    · exact Or.inr (residueSpace_mono _ _ h)
  obtain ⟨b, hb⟩ := Langlands.Algebra.exists_basis_flag_of_isChain m (Module.finrank_fin_fun (residue K D)) _ hchainW
  -- the linear automorphism sending the standard basis to `b`, and its matrix
  let e := Pi.basisFun (residue K D) (Fin m)
  let φ := e.equiv b (Equiv.refl _)
  let X : Matrix (Fin m) (Fin m) (residue K D) := LinearMap.toMatrix' φ.toLinearMap
  let Xinv : Matrix (Fin m) (Fin m) (residue K D) :=
    LinearMap.toMatrix' φ.symm.toLinearMap
  have hXXinv : X * Xinv = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun w => φ.apply_symm_apply w
  have hXinvX : Xinv * X = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun w => φ.symm_apply_apply w
  -- an integral lift of `X`
  let lift : residue K D → integers K D := Function.surjInv (residueMap_surjective (K := K) (D := D))
  let x₀ : Matrix (Fin m) (Fin m) (integers K D) := X.map lift
  have hx₀ : x₀.map (residueMap K D) = X := by
    ext i j
    exact Function.surjInv_eq (residueMap_surjective (K := K) (D := D)) (X i j)
  have hunit : IsUnit x₀ := isUnit_of_isUnit_map_residueMap x₀ (by
    rw [hx₀]
    exact ⟨⟨X, Xinv, hXXinv, hXinvX⟩, rfl⟩)
  obtain ⟨xu, hxu⟩ := hunit
  let x : (Matrix (Fin m) (Fin m) D)ˣ :=
    Units.map ((integers K D).subtype.mapMatrix (m := Fin m) :
      Matrix (Fin m) (Fin m) (integers K D) →+* _).toMonoidHom xu
  have hxval : (x : Matrix (Fin m) (Fin m) D) = (xu : Matrix _ _ (integers K D)).map Subtype.val :=
    rfl
  have hmulVecLin : ((xu : Matrix _ _ (integers K D)).map (residueMap K D)).mulVecLin =
      φ.toLinearMap := by
    rw [hxu, hx₀]
    exact LinearMap.ext fun w => by
      rw [Matrix.mulVecLin_apply]
      exact LinearMap.toMatrix'_mulVec _ w
  have he_map : e.map φ = b := by
    simp [φ, Basis.map_equiv]
  -- every flag of the standard basis is mapped to the corresponding flag of `b`
  have hflag : ∀ k : Fin (m + 1),
      (residueSpace K D m (stdLattice K D m ((m : ℤ) - (k : ℕ))) (isRightIntegral_stdLattice _)).map
        ((xu : Matrix _ _ (integers K D)).map (residueMap K D)).mulVecLin = b.flag k := by
    intro k
    rw [residueSpace_stdLattice, hmulVecLin, ← he_map, Basis.flag_map]
  have hΛ : ∀ s : ℤ, 0 ≤ s → s ≤ m →
      stdLattice K D m m ≤ stdLattice K D m s ∧ stdLattice K D m s ≤ stdLattice K D m 0 :=
    fun s h0 hm => ⟨stdLattice_antitone hm, stdLattice_antitone h0⟩
  refine ⟨x, ?_, fun M hMmem => ?_⟩
  · -- `x Λ_0 = Λ_0`
    have htop : residueSpace K D m (stdLattice K D m 0) (isRightIntegral_stdLattice _) = ⊤ := by
      have := residueSpace_stdLattice (K := K) (D := D) (m := m) (Fin.last m)
      simp only [Fin.val_last, sub_self, Basis.flag_last] at this
      exact this
    have h0 : residueSpace K D m (stdLattice K D m 0) (isRightIntegral_stdLattice _) =
        (residueSpace K D m (stdLattice K D m 0) (isRightIntegral_stdLattice _)).map
          ((xu : Matrix _ _ (integers K D)).map (residueMap K D)).mulVecLin := by
      rw [htop, Submodule.map_top, hmulVecLin, LinearEquiv.range]
    have := eq_latMap_of_residueSpace_eq xu (isRightIntegral_stdLattice 0)
      (hΛ 0 le_rfl (by positivity)).1 le_rfl (isRightIntegral_stdLattice 0)
      (hΛ 0 le_rfl (by positivity)).1 le_rfl h0
    rw [hxval]
    exact this.symm
  · obtain ⟨hMi, hMm, hM0⟩ := hM M hMmem
    obtain ⟨k, hk⟩ := hb (W M) (Finset.mem_image_of_mem W hMmem)
    rw [hW M hMi] at hk
    have hkm : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
    refine ⟨m - k, Nat.sub_le _ _, ?_⟩
    have hs : ((m - (k : ℕ) : ℕ) : ℤ) = (m : ℤ) - (k : ℕ) := by push_cast [hkm]; ring
    rw [hs, hxval]
    exact eq_latMap_of_residueSpace_eq xu hMi hMm hM0 (isRightIntegral_stdLattice _)
      (hΛ _ (by omega) (by omega)).1 (hΛ _ (by omega) (by omega)).2 (by rw [hflag, hk])

end Residue

end Langlands.CentralDivision
