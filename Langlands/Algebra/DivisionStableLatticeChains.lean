import Langlands.Algebra.DivisionLatticeIndex
import Langlands.Combinatorics.OrbitCliqueEulerCharacteristicProof

/-! # Chains of stable lattices in `D^m` and their alternating count -/

noncomputable section

open Matrix Langlands.Combinatorics

namespace Langlands.CentralDivision

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ}

/-! ### Right translates and sums of lattices -/

theorem rmulLat_rmulLat (L : AddSubgroup (Fin m → D)) (c c' : D) :
    rmulLat m (rmulLat m L c) c' = rmulLat m L (c * c') := by
  simp only [rmulLat, AddSubgroup.map_map]
  congr 1
  refine AddMonoidHom.ext fun v => funext fun a => ?_
  simp [rmulHom_apply, mul_assoc]

theorem rmulLat_one (L : AddSubgroup (Fin m → D)) : rmulLat m L 1 = L := by
  have : rmulHom m (1 : D) = AddMonoidHom.id _ :=
    AddMonoidHom.ext fun v => funext fun a => by simp [rmulHom_apply]
  rw [rmulLat, this, AddSubgroup.map_id]

theorem rmulLat_mono {L L' : AddSubgroup (Fin m → D)} (h : L ≤ L') (c : D) :
    rmulLat m L c ≤ rmulLat m L' c :=
  AddSubgroup.map_mono h

theorem rmulLat_zpow_zpow (L : AddSubgroup (Fin m → D)) (k l : ℤ) :
    rmulLat m (rmulLat m L (uniformizer K D ^ k)) (uniformizer K D ^ l) =
      rmulLat m L (uniformizer K D ^ (k + l)) := by
  rw [rmulLat_rmulLat, zpow_add₀ (uniformizer_ne_zero K D)]

theorem rmulLat_latMap_stdLattice_zero (g : (Matrix (Fin m) (Fin m) D)ˣ) (k : ℤ) :
    rmulLat m (latMap m ↑g (stdLattice K D m 0)) (uniformizer K D ^ k) =
      latMap m ↑g (stdLattice K D m (m * k)) := by
  rw [← latMap_rmulLat, rmulLat_stdLattice, zero_add]

theorem IsLattice.rmulLat_zpow {L : AddSubgroup (Fin m → D)} (hL : IsLattice K D m L) (k : ℤ) :
    IsLattice K D m (rmulLat m L (uniformizer K D ^ k)) := by
  obtain ⟨g, rfl⟩ := exists_eq_latMap_stdLattice_zero hL
  rw [rmulLat_latMap_stdLattice_zero]
  exact isLattice_latMap_stdLattice g _

/-- For `m > 0` and a lattice `L`, `idx (L ϖ^k) = idx L + m k`. -/
theorem latIdx_rmulLat_zpow (hm : 0 < m) {L : AddSubgroup (Fin m → D)} (hL : IsLattice K D m L)
    (k : ℤ) : latIdx K D m (rmulLat m L (uniformizer K D ^ k)) = latIdx K D m L + m * k := by
  obtain ⟨g, rfl⟩ := exists_eq_latMap_stdLattice_zero hL
  rw [rmulLat_latMap_stdLattice_zero, latIdx_latMap hm, latIdx_latMap hm, add_zero]

theorem IsLattice.sup {L L' : AddSubgroup (Fin m → D)} (hL : IsLattice K D m L)
    (hL' : IsLattice K D m L') : IsLattice K D m (L ⊔ L') := by
  obtain ⟨h1, k, hk1, hk2⟩ := hL
  obtain ⟨h1', k', hk1', hk2'⟩ := hL'
  have hmono : ∀ {a b : ℕ}, a ≤ b → (m : ℤ) * a ≤ m * b := fun h =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg m)
  have hk := hmono (le_max_left k k')
  have hk' := hmono (le_max_right k k')
  refine ⟨isRightIntegral_sup h1 h1', max k k', ?_, sup_le ?_ ?_⟩
  · exact (stdLattice_antitone hk).trans (hk1.trans le_sup_left)
  · refine hk2.trans (stdLattice_antitone ?_)
    rw [mul_neg, mul_neg]
    exact neg_le_neg hk
  · refine hk2'.trans (stdLattice_antitone ?_)
    rw [mul_neg, mul_neg]
    exact neg_le_neg hk'

/-! ### The ordered set of stable lattices -/

variable (K D m) in
/-- The lattices `L` in `D^m` with `Y L ⊆ L`, ordered by inclusion. -/
abbrev StableLattice (Y : Matrix (Fin m) (Fin m) D) : Type u :=
  {L : AddSubgroup (Fin m → D) // IsLattice K D m L ∧ latMap m Y L ≤ L}

variable {Y : Matrix (Fin m) (Fin m) D}

instance : SemilatticeSup (StableLattice K D m Y) :=
  Subtype.semilatticeSup fun _ _ hL hL' =>
    ⟨hL.1.sup hL'.1, by rw [latMap, AddSubgroup.map_sup]; exact sup_le_sup hL.2 hL'.2⟩

theorem latMap_rmulLat_le {L : AddSubgroup (Fin m → D)} (h : latMap m Y L ≤ L) (c : D) :
    latMap m Y (rmulLat m L c) ≤ rmulLat m L c := by
  rw [latMap_rmulLat]
  exact rmulLat_mono h c

variable (K D m Y) in
/-- Right multiplication by the uniformizer `ϖ`, an order automorphism of the stable lattices. -/
def stableShift : StableLattice K D m Y ≃o StableLattice K D m Y where
  toFun L := ⟨rmulLat m L.1 (uniformizer K D ^ (1 : ℤ)), L.2.1.rmulLat_zpow 1,
    latMap_rmulLat_le L.2.2 _⟩
  invFun L := ⟨rmulLat m L.1 (uniformizer K D ^ (-1 : ℤ)), L.2.1.rmulLat_zpow (-1),
    latMap_rmulLat_le L.2.2 _⟩
  left_inv L := Subtype.ext (by
    simp only [rmulLat_zpow_zpow, add_neg_cancel, zpow_zero, rmulLat_one])
  right_inv L := Subtype.ext (by
    simp only [rmulLat_zpow_zpow, neg_add_cancel, zpow_zero, rmulLat_one])
  map_rel_iff' {L L'} := by
    change rmulLat m L.1 _ ≤ rmulLat m L'.1 _ ↔ L.1 ≤ L'.1
    refine ⟨fun h => ?_, fun h => rmulLat_mono h _⟩
    have := rmulLat_mono h (uniformizer K D ^ (-1 : ℤ))
    simpa only [rmulLat_zpow_zpow, add_neg_cancel, zpow_zero, rmulLat_one] using this

theorem stableShift_zpow_apply (k : ℤ) (L : StableLattice K D m Y) :
    ((stableShift K D m Y ^ k) L).1 = rmulLat m L.1 (uniformizer K D ^ k) := by
  induction k using Int.induction_on generalizing L with
  | zero => simp only [zpow_zero, RelIso.one_apply, rmulLat_one]
  | succ k ih =>
    rw [zpow_add_one, RelIso.mul_apply, ih]
    change rmulLat m (rmulLat m L.1 (uniformizer K D ^ (1 : ℤ))) _ = _
    rw [rmulLat_zpow_zpow, add_comm]
  | pred k ih =>
    rw [zpow_sub_one, RelIso.mul_apply, ih]
    change rmulLat m (rmulLat m L.1 (uniformizer K D ^ (-1 : ℤ))) _ = _
    rw [rmulLat_zpow_zpow]
    congr 2
    ring

theorem latIdx_stableShift_zpow (hm : 0 < m) (k : ℤ) (L : StableLattice K D m Y) :
    latIdx K D m ((stableShift K D m Y ^ k) L).1 = latIdx K D m L.1 + m * k := by
  rw [stableShift_zpow_apply, latIdx_rmulLat_zpow hm L.2.1]

theorem stableShift_lt (hm : 0 < m) (L : StableLattice K D m Y) : stableShift K D m Y L < L := by
  refine lt_of_le_of_ne ?_ fun h => ?_
  · change rmulLat m L.1 (uniformizer K D ^ (1 : ℤ)) ≤ L.1
    rw [zpow_one]
    exact rmulLat_le_of_isRightIntegral L.2.1.1 uniformizer_mem_lattice_zero
  · have h' := latIdx_stableShift_zpow hm 1 L
    rw [zpow_one, h] at h'
    have : (0 : ℤ) < m := by exact_mod_cast hm
    omega

theorem exists_stableShift_pow_le (L L' : StableLattice K D m Y) :
    ∃ k : ℕ, (stableShift K D m Y ^ k) L ≤ L' := by
  obtain ⟨-, a, -, ha⟩ := L.2.1
  obtain ⟨-, b, hb, -⟩ := L'.2.1
  refine ⟨a + b, ?_⟩
  change ((stableShift K D m Y ^ (a + b)) L).1 ≤ L'.1
  rw [← zpow_natCast, stableShift_zpow_apply]
  refine (rmulLat_mono ha _).trans ?_
  rw [rmulLat_stdLattice]
  refine Eq.trans_le ?_ hb
  congr 1
  push_cast
  ring

/-! ### Representatives of orbits in an index window -/

theorem orbitSetoid_rel_iff {P : Type*} [Preorder P] {σ : P ≃o P} {x y : P} :
    (orbitSetoid σ).r x y ↔ ∃ k : ℤ, (σ ^ k) x = y :=
  Iff.rfl

variable (K D m Y) in
/-- The stable lattices whose index lies in the window `[j, j + m)`. -/
def InWindow (j : ℤ) (L : StableLattice K D m Y) : Prop :=
  j ≤ latIdx K D m L.1 ∧ latIdx K D m L.1 < j + m

theorem inWindow_zpow (hm : 0 < m) (j : ℤ) (L : StableLattice K D m Y) :
    InWindow K D m Y j ((stableShift K D m Y ^ (-((latIdx K D m L.1 - j) / m))) L) := by
  rw [InWindow, latIdx_stableShift_zpow hm]
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_add_mul_ediv (latIdx K D m L.1 - j) m
  have h2 := Int.emod_nonneg (latIdx K D m L.1 - j) hm'.ne'
  have h3 := Int.emod_lt_of_pos (latIdx K D m L.1 - j) hm'
  rw [mul_neg]
  constructor <;> linarith

theorem eq_of_inWindow (hm : 0 < m) {j : ℤ} {L L' : StableLattice K D m Y}
    (hL : InWindow K D m Y j L) (hL' : InWindow K D m Y j L')
    (h : (orbitSetoid (stableShift K D m Y)).r L L') : L = L' := by
  obtain ⟨k, rfl⟩ := orbitSetoid_rel_iff.mp h
  have hk := latIdx_stableShift_zpow hm k L
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hk0 : k = 0 := by
    obtain ⟨h1, h2⟩ := hL
    obtain ⟨h1', h2'⟩ := hL'
    have hlt : (m : ℤ) * k < m * 1 := by linarith
    have hgt : (m : ℤ) * (-1) < m * k := by linarith
    have := lt_of_mul_lt_mul_left hlt hm'.le
    have := lt_of_mul_lt_mul_left hgt hm'.le
    omega
  rw [hk0, zpow_zero, RelIso.one_apply]

variable (K D m Y) in
/-- A representative of an orbit of `L ↦ L ϖ`, obtained from `o.out` by a power of the shift;
for `m > 0` its index lies in `[j, j + m)` (`windowRep_inWindow`). -/
def windowRep (j : ℤ) (o : Quotient (orbitSetoid (stableShift K D m Y))) :
    StableLattice K D m Y :=
  (stableShift K D m Y ^ (-((latIdx K D m o.out.1 - j) / m))) o.out

theorem windowRep_inWindow (hm : 0 < m) (j : ℤ) (o : Quotient (orbitSetoid (stableShift K D m Y))) :
    InWindow K D m Y j (windowRep K D m Y j o) :=
  inWindow_zpow hm j _

theorem mk_windowRep (j : ℤ) (o : Quotient (orbitSetoid (stableShift K D m Y))) :
    Quotient.mk _ (windowRep K D m Y j o) = o := by
  conv_rhs => rw [← Quotient.out_eq o]
  exact (Quotient.sound (orbitSetoid_rel_iff.mpr ⟨-((latIdx K D m o.out.1 - j) / m), rfl⟩)).symm

theorem windowRep_mk (hm : 0 < m) {j : ℤ} {L : StableLattice K D m Y}
    (hL : InWindow K D m Y j L) : windowRep K D m Y j (Quotient.mk _ L) = L :=
  eq_of_inWindow hm (windowRep_inWindow hm j _) hL
    (Quotient.exact (mk_windowRep j (Quotient.mk _ L)))

/-- For `m > 0`, the orbits are finite in number when some window contains finitely many stable
lattices. -/
theorem finite_orbits (hm : 0 < m) (j : ℤ) (hfin : {L | InWindow K D m Y j L}.Finite) :
    Finite (Quotient (orbitSetoid (stableShift K D m Y))) := by
  have : Finite {L // InWindow K D m Y j L} := hfin.to_subtype
  refine Finite.of_surjective (fun L : {L // InWindow K D m Y j L} => Quotient.mk _ L.1) ?_
  intro o
  exact ⟨⟨windowRep K D m Y j o, windowRep_inWindow hm j o⟩, mk_windowRep j o⟩

/-! ### Adjacent orbits -/

variable (K D m) in
/-- Two lattices form a cyclic chain: the one of smaller index contains the other, which
contains the first times `ϖ`. -/
def ChainPair (L L' : AddSubgroup (Fin m → D)) : Prop :=
  latIdx K D m L ≤ latIdx K D m L' → L' ≤ L ∧ rmulLat m L (uniformizer K D) ≤ L'

theorem stableShift_apply_val (L : StableLattice K D m Y) :
    (stableShift K D m Y L).1 = rmulLat m L.1 (uniformizer K D) := by
  change rmulLat m L.1 (uniformizer K D ^ (1 : ℤ)) = _
  rw [zpow_one]

/-- For `m > 0`, a strict cyclic pair `y < x`, `x ϖ < y` has `idx x < idx y < idx x + m`. -/
theorem latIdx_lt_of_adjacent (hm : 0 < m) {x y : StableLattice K D m Y} (h1 : y < x)
    (h2 : stableShift K D m Y x < y) :
    latIdx K D m x.1 < latIdx K D m y.1 ∧ latIdx K D m y.1 < latIdx K D m x.1 + m := by
  rw [← Subtype.coe_lt_coe] at h1 h2
  rw [stableShift_apply_val] at h2
  obtain ⟨s, hsm, hs, hs0, hsm'⟩ := exists_latIdx_of_between hm x.2.1 y.2.1.1 h2.le h1.le
  have hs1 : s ≠ 0 := fun h => h1.ne (hs0 h)
  have hs2 : s ≠ m := fun h => h2.ne (hsm' h).symm
  have : (s : ℤ) < m := by exact_mod_cast lt_of_le_of_ne hsm hs2
  have : (0 : ℤ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs1
  constructor <;> omega

theorem chainPair_of_orbitAdjacent (hm : 0 < m) {j : ℤ} {L L' : StableLattice K D m Y}
    (hL : InWindow K D m Y j L) (hL' : InWindow K D m Y j L')
    (h : OrbitAdjacent (stableShift K D m Y) (Quotient.mk _ L) (Quotient.mk _ L')) :
    ChainPair K D m L.1 L'.1 := by
  obtain ⟨x, y, hx, hy, h1, h2⟩ := h
  obtain ⟨a, rfl⟩ := orbitSetoid_rel_iff.mp (Quotient.exact hx.symm)
  obtain ⟨b, rfl⟩ := orbitSetoid_rel_iff.mp (Quotient.exact hy.symm)
  obtain ⟨i1, i2⟩ := latIdx_lt_of_adjacent hm h1 h2
  rw [latIdx_stableShift_zpow hm, latIdx_stableShift_zpow hm] at i1 i2
  obtain ⟨w1, w2⟩ := hL
  obtain ⟨w1', w2'⟩ := hL'
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  -- `b - a ∈ {0, 1}`
  have hba1 : (m : ℤ) * (b - a) < m * 2 := by linarith
  have hba0 : (m : ℤ) * (-1) < m * (b - a) := by linarith
  have hba1' := lt_of_mul_lt_mul_left hba1 hm'.le
  have hba0' := lt_of_mul_lt_mul_left hba0 hm'.le
  set σ := stableShift K D m Y
  have hσ : ∀ k : ℤ, ∀ x y : StableLattice K D m Y, (σ ^ k) x < (σ ^ k) y ↔ x < y :=
    fun k x y => (σ ^ k).lt_iff_lt
  rcases (show b = a ∨ b = a + 1 by omega) with rfl | rfl
  · have hc : σ ((σ ^ b) L) = (σ ^ b) (σ L) := by
      rw [← RelIso.mul_apply, ← RelIso.mul_apply, (Commute.self_zpow σ b).eq]
    rw [hσ] at h1
    rw [hc, hσ] at h2
    intro _
    exact ⟨Subtype.coe_le_coe.mpr h1.le,
      (stableShift_apply_val L).symm.trans_le (Subtype.coe_le_coe.mpr h2.le)⟩
  · intro hle
    exfalso
    linarith

theorem orbitAdjacent_of_chainPair {L L' : StableLattice K D m Y}
    (hne : (Quotient.mk _ L : Quotient (orbitSetoid (stableShift K D m Y))) ≠ Quotient.mk _ L')
    (h : ChainPair K D m L.1 L'.1) (h' : ChainPair K D m L'.1 L.1) :
    OrbitAdjacent (stableShift K D m Y) (Quotient.mk _ L) (Quotient.mk _ L') := by
  set σ := stableShift K D m Y
  have hσL : ∀ M : StableLattice K D m Y,
      (Quotient.mk _ (σ M) : Quotient (orbitSetoid σ)) = Quotient.mk _ M :=
    fun M => (Quotient.sound (orbitSetoid_rel_iff.mpr ⟨1, by rw [zpow_one]⟩)).symm
  rcases le_total (latIdx K D m L.1) (latIdx K D m L'.1) with hle | hle
  · obtain ⟨h1, h2⟩ := h hle
    refine ⟨L, L', rfl, rfl, lt_of_le_of_ne h1 fun e => hne (by rw [e]), ?_⟩
    refine lt_of_le_of_ne (by rw [← Subtype.coe_le_coe, stableShift_apply_val]; exact h2)
      fun e => hne ?_
    rw [← e, hσL]
  · obtain ⟨h1, h2⟩ := h' hle
    have h1' : L < L' := lt_of_le_of_ne h1 fun e => hne (by rw [e])
    have h2' : σ L' < L := by
      refine lt_of_le_of_ne (by rw [← Subtype.coe_le_coe, stableShift_apply_val]; exact h2)
        fun e => hne ?_
      rw [← e, hσL]
    exact ⟨L, σ L', rfl, hσL L', h2', σ.lt_iff_lt.mpr h1'⟩

/-! ### Chains of stable lattices with prescribed indices -/

variable (K D m Y) in
/-- The finite sets `𝓛` of stable lattices whose indices are `j + t` and which form a cyclic
chain: for `idx L ≤ idx L'` in `𝓛`, `L ϖ ⊆ L' ⊆ L`. -/
def stableChains (j : ℤ) (t : Finset ℤ) : Set (Finset (AddSubgroup (Fin m → D))) :=
  {𝓛 | (∀ L ∈ 𝓛, IsLattice K D m L ∧ latMap m Y L ≤ L) ∧
    𝓛.image (fun L => latIdx K D m L - j) = t ∧ ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, ChainPair K D m L L'}

theorem chainPair_self {L : AddSubgroup (Fin m → D)} (hL : IsRightIntegral K D m L) :
    ChainPair K D m L L :=
  fun _ => ⟨le_rfl, rmulLat_le_of_isRightIntegral hL uniformizer_mem_lattice_zero⟩

theorem inWindow_of_mem_stableChains {j : ℤ} {t : Finset ℤ} (ht : t ⊆ Finset.Ico 0 (m : ℤ))
    {𝓛 : Finset (AddSubgroup (Fin m → D))} (h𝓛 : 𝓛 ∈ stableChains K D m Y j t)
    {L : AddSubgroup (Fin m → D)} (hL : L ∈ 𝓛) : InWindow K D m Y j ⟨L, h𝓛.1 L hL⟩ := by
  have hmem : latIdx K D m L - j ∈ t := by
    rw [← h𝓛.2.1]
    exact Finset.mem_image_of_mem _ hL
  have := Finset.mem_Ico.mp (ht hmem)
  show j ≤ latIdx K D m L ∧ latIdx K D m L < j + m
  constructor <;> linarith [this.1, this.2]

/-! ### The alternating count of chains -/

variable (K D m Y) in
/-- The index of the window representative of an orbit, relative to `j`. -/
def windowIdx (j : ℤ) (o : Quotient (orbitSetoid (stableShift K D m Y))) : ℤ :=
  latIdx K D m (windowRep K D m Y j o).1 - j

theorem windowIdx_mem_Ico (hm : 0 < m) (j : ℤ)
    (o : Quotient (orbitSetoid (stableShift K D m Y))) :
    windowIdx K D m Y j o ∈ Finset.Ico 0 (m : ℤ) := by
  obtain ⟨h1, h2⟩ := windowRep_inWindow hm j o
  rw [Finset.mem_Ico, windowIdx]
  constructor <;> linarith

theorem chainPair_windowRep (hm : 0 < m) {j : ℤ}
    {S : Finset (Quotient (orbitSetoid (stableShift K D m Y)))}
    (hS : (↑S : Set _).Pairwise (OrbitAdjacent (stableShift K D m Y))) {o o' : Quotient _}
    (ho : o ∈ S) (ho' : o' ∈ S) :
    ChainPair K D m (windowRep K D m Y j o).1 (windowRep K D m Y j o').1 := by
  by_cases h : o = o'
  · subst h
    exact chainPair_self (windowRep K D m Y j o).2.1.1
  · have := hS ho ho' h
    rw [← mk_windowRep j o, ← mk_windowRep j o'] at this
    exact chainPair_of_orbitAdjacent hm (windowRep_inWindow hm j o) (windowRep_inWindow hm j o')
      this

theorem card_image_windowIdx (hm : 0 < m) (j : ℤ)
    {S : Finset (Quotient (orbitSetoid (stableShift K D m Y)))}
    (hS : (↑S : Set _).Pairwise (OrbitAdjacent (stableShift K D m Y))) :
    (S.image (windowIdx K D m Y j)).card = S.card := by
  refine Finset.card_image_of_injOn fun o ho o' ho' h => ?_
  by_contra hne
  have h1 := chainPair_windowRep (j := j) hm hS ho ho'
  have h2 := chainPair_windowRep (j := j) hm hS ho' ho
  have he : latIdx K D m (windowRep K D m Y j o).1 = latIdx K D m (windowRep K D m Y j o').1 := by
    have h' : windowIdx K D m Y j o = windowIdx K D m Y j o' := h
    rw [windowIdx, windowIdx] at h'
    linarith
  have := le_antisymm (h2 he.ge).1 (h1 he.le).1
  apply hne
  rw [← mk_windowRep j o, ← mk_windowRep j o', Subtype.ext this]

theorem ncard_stableChains (hm : 0 < m) (j : ℤ) {t : Finset ℤ} (ht : t ⊆ Finset.Ico 0 (m : ℤ))
    (htne : t.Nonempty) (C : Finset (Finset (Quotient (orbitSetoid (stableShift K D m Y)))))
    (hC : ∀ S, S ∈ C ↔ S.Nonempty ∧ (↑S : Set _).Pairwise (OrbitAdjacent (stableShift K D m Y))) :
    (stableChains K D m Y j t).ncard =
      (C.filter (fun S => S.image (windowIdx K D m Y j) = t)).card := by
  classical
  rw [← Set.ncard_coe_finset]
  symm
  refine Set.ncard_congr (fun S _ => S.image (fun o => (windowRep K D m Y j o).1)) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSC, hSt⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
    obtain ⟨-, hpw⟩ := (hC S).mp hSC
    refine ⟨?_, ?_, ?_⟩
    · intro L hL
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp hL
      exact (windowRep K D m Y j o).2
    · rw [Finset.image_image]
      exact hSt
    · intro L hL L' hL'
      obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨o', ho', rfl⟩ := Finset.mem_image.mp hL'
      exact chainPair_windowRep hm hpw ho ho'
  · intro S S' _ _ h
    refine Finset.image_injective (fun o o' e => ?_) h
    have e' : (windowRep K D m Y j o).1 = (windowRep K D m Y j o').1 := e
    rw [← mk_windowRep j o, ← mk_windowRep j o', Subtype.ext e']
  · intro 𝓛 h𝓛
    have hrep : ∀ x : StableLattice K D m Y, x.1 ∈ 𝓛 →
        windowRep K D m Y j (Quotient.mk _ x) = x :=
      fun x hx => windowRep_mk hm (inWindow_of_mem_stableChains ht h𝓛 hx)
    set S : Finset (Quotient (orbitSetoid (stableShift K D m Y))) :=
      (𝓛.subtype (fun L => IsLattice K D m L ∧ latMap m Y L ≤ L)).image (Quotient.mk _)
    have hS : S.image (fun o => (windowRep K D m Y j o).1) = 𝓛 := by
      ext L
      rw [Finset.image_image, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [Finset.mem_subtype] at hx
        simp only [Function.comp, hrep x hx]
        exact hx
      · intro hL
        refine ⟨⟨L, h𝓛.1 L hL⟩, Finset.mem_subtype.mpr hL, ?_⟩
        simp only [Function.comp, hrep ⟨L, h𝓛.1 L hL⟩ hL]
    refine ⟨S, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hC S).mpr ⟨?_, ?_⟩, ?_⟩), hS⟩
    · obtain ⟨s, hs⟩ := htne
      rw [← h𝓛.2.1] at hs
      obtain ⟨L, hL, -⟩ := Finset.mem_image.mp hs
      exact ⟨_, Finset.mem_image_of_mem _
        (Finset.mem_subtype.mpr (show (⟨L, h𝓛.1 L hL⟩ : StableLattice K D m Y).1 ∈ 𝓛 from hL))⟩
    · intro o ho o' ho' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ho)
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ho')
      rw [Finset.mem_subtype] at hx hx'
      exact orbitAdjacent_of_chainPair hne (h𝓛.2.2 _ hx _ hx') (h𝓛.2.2 _ hx' _ hx)
    · have : S.image (windowIdx K D m Y j) =
          (S.image fun o => (windowRep K D m Y j o).1).image (fun L => latIdx K D m L - j) := by
        exact (Finset.image_image (f := fun o => (windowRep K D m Y j o).1)
          (g := fun L => latIdx K D m L - j) (s := S)).symm
      rw [this, hS, h𝓛.2.1]

variable (m) in
/-- The nonempty subsets of `{0, …, m - 1}`. -/
def cyclicTypes : Finset (Finset ℤ) :=
  (Finset.Ico 0 (m : ℤ)).powerset.filter Finset.Nonempty

/-- **The alternating count of chains of stable lattices is one.** Let `m > 0`, let `Y` be a
matrix with a stable lattice, and suppose that only finitely many stable lattices have index in
`[j, j + m)`. Then the sum over nonempty `t ⊆ {0, …, m - 1}` of `(-1)^{|t| - 1}` times the number
of cyclic chains of stable lattices with indices `j + t` is `1`. -/
theorem sum_ncard_stableChains (hm : 0 < m) (hne : ∃ L, IsLattice K D m L ∧ latMap m Y L ≤ L)
    (j : ℤ) (hfin : {L | IsLattice K D m L ∧ latMap m Y L ≤ L ∧ j ≤ latIdx K D m L ∧
      latIdx K D m L < j + m}.Finite) :
    ∑ t ∈ cyclicTypes m, (-1 : ℤ) ^ (t.card - 1) * ((stableChains K D m Y j t).ncard : ℤ) = 1 := by
  classical
  have hfin' : {L : StableLattice K D m Y | InWindow K D m Y j L}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun L hL => ⟨L.2.1, L.2.2, hL⟩
  obtain ⟨L₀, hL₀⟩ := hne
  have : Nonempty (StableLattice K D m Y) := ⟨⟨L₀, hL₀⟩⟩
  have := finite_orbits hm j hfin'
  let _ : Fintype (Quotient (orbitSetoid (stableShift K D m Y))) := Fintype.ofFinite _
  have hECT := orbitCliqueEulerCharacteristic (StableLattice K D m Y) (stableShift K D m Y)
    (stableShift_lt hm) exists_stableShift_pow_le
  refine Eq.trans ?_ hECT
  rw [cliqueEulerCharacteristic,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset (Quotient (orbitSetoid (stableShift K D m Y))) =>
        S.image (windowIdx K D m Y j))
      (t := cyclicTypes m)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [cyclicTypes, Finset.mem_filter, Finset.mem_powerset] at ht
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ) ^ (t.card - 1)), Finset.sum_const,
      nsmul_eq_mul, mul_comm]
    · congr 2
      exact ncard_stableChains hm j ht.1 ht.2 _ fun S => by simp
    · intro S hS
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS1
      rw [← hS2, card_image_windowIdx hm j hS1.2]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    rw [cyclicTypes, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx => ?_, hS.1.image _⟩
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp hx
    exact windowIdx_mem_Ico hm j o

end Langlands.CentralDivision
