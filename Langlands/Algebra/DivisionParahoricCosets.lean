import Langlands.Algebra.DivisionStableLatticeChains

/-! # Cosets of parahoric subgroups and chains of stable lattices -/

noncomputable section

open Matrix Pointwise

namespace Langlands.CentralDivision

universe u

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {m : ℕ} {Y : Matrix (Fin m) (Fin m) D}

theorem latMap_inv_le_iff (g : (Matrix (Fin m) (Fin m) D)ˣ) (M L : AddSubgroup (Fin m → D)) :
    latMap m ↑g⁻¹ M ≤ L ↔ M ≤ latMap m ↑g L := by
  constructor
  · intro h
    have := latMap_mono (↑g : Matrix (Fin m) (Fin m) D) h
    rwa [latMap_latMap_inv] at this
  · intro h
    have := latMap_mono (↑g⁻¹ : Matrix (Fin m) (Fin m) D) h
    rwa [latMap_inv_latMap] at this

/-- `g⁻¹ Y g ∈ 𝔄_t` if and only if the lattices `g Λ_s`, `s ∈ t`, are `Y`-stable. -/
theorem conj_mem_parahoricOrder_iff {t : Finset ℤ} {g : (Matrix (Fin m) (Fin m) D)ˣ} :
    ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * Y *
      (g : Matrix (Fin m) (Fin m) D) ∈ parahoricOrder K D m t ↔
      ∀ s ∈ t, latMap m Y (latMap m ↑g (stdLattice K D m s)) ≤
        latMap m ↑g (stdLattice K D m s) := by
  rw [mem_parahoricOrder]
  refine forall₂_congr fun s _ => ?_
  rw [latMap_mul, latMap_mul, latMap_inv_le_iff]

open Classical in
variable (K D m) in
/-- The lattices `g Λ_s` for `s ∈ t`. -/
def latticeChainOf (t : Finset ℤ) (g : (Matrix (Fin m) (Fin m) D)ˣ) :
    Finset (AddSubgroup (Fin m → D)) :=
  t.image fun s => latMap m ↑g (stdLattice K D m s)

theorem latMap_stdLattice_rmulLat (g : (Matrix (Fin m) (Fin m) D)ˣ) (s : ℤ) :
    rmulLat m (latMap m ↑g (stdLattice K D m s)) (uniformizer K D) =
      latMap m ↑g (stdLattice K D m (s + m)) := by
  rw [← latMap_rmulLat, ← zpow_one (uniformizer K D), rmulLat_stdLattice, mul_one]

theorem latticeChainOf_mem_stableChains (hm : 0 < m) {t : Finset ℤ}
    (ht : t ⊆ Finset.Ico 0 (m : ℤ)) {g : (Matrix (Fin m) (Fin m) D)ˣ}
    (hg : ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * Y *
      (g : Matrix (Fin m) (Fin m) D) ∈ parahoricOrder K D m t) :
    latticeChainOf K D m t g ∈ stableChains K D m Y (matDeg K D m g) t := by
  classical
  rw [conj_mem_parahoricOrder_iff] at hg
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨isLattice_latMap_stdLattice g s, hg s hs⟩
  · rw [latticeChainOf, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := t)]
    refine Finset.image_congr fun s _ => ?_
    simp only [Function.comp, latIdx_latMap hm, id]
    ring
  · intro L hL L' hL'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.mp hL'
    intro hle
    rw [latIdx_latMap hm, latIdx_latMap hm] at hle
    have h1 := Finset.mem_Ico.mp (ht hs)
    have h2 := Finset.mem_Ico.mp (ht hs')
    refine ⟨latMap_mono _ (stdLattice_antitone (by linarith)), ?_⟩
    rw [latMap_stdLattice_rmulLat]
    exact latMap_mono _ (stdLattice_antitone (by linarith))

/-- For `m > 0` and a nonempty type `t`, every cyclic chain of stable lattices with indices
`j + t` is `{g Λ_s : s ∈ t}` for some `g` of degree `j` with `g⁻¹ Y g ∈ 𝔄_t`. -/
theorem exists_latticeChainOf_eq (hm : 0 < m) {j : ℤ} {t : Finset ℤ} (htne : t.Nonempty)
    {𝓛 : Finset (AddSubgroup (Fin m → D))} (h𝓛 : 𝓛 ∈ stableChains K D m Y j t) :
    ∃ g : (Matrix (Fin m) (Fin m) D)ˣ, ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * Y *
      (g : Matrix (Fin m) (Fin m) D) ∈ parahoricOrder K D m t ∧
      matDeg K D m g = j ∧ latticeChainOf K D m t g = 𝓛 := by
  classical
  obtain ⟨hstab, himg, hpair⟩ := h𝓛
  set s₀ := t.min' htne
  have hs₀ : s₀ ∈ t := t.min'_mem htne
  have hidx : ∀ L ∈ 𝓛, latIdx K D m L - j ∈ t := fun L hL => by
    rw [← himg]
    exact Finset.mem_image_of_mem _ hL
  obtain ⟨L₀, hL₀, hL₀s⟩ : ∃ L₀ ∈ 𝓛, latIdx K D m L₀ - j = s₀ := by
    rw [← himg] at hs₀
    exact Finset.mem_image.mp hs₀
  have hmin : ∀ L ∈ 𝓛, latIdx K D m L₀ ≤ latIdx K D m L := fun L hL => by
    have := t.min'_le _ (hidx L hL)
    linarith
  obtain ⟨g₁, hg₁, hg₁𝓛⟩ := exists_latMap_stdLattice_of_isChain (hstab L₀ hL₀).1 𝓛
    (fun L hL => ⟨(hstab L hL).1.1, ((hpair L₀ hL₀ L hL) (hmin L hL)).2,
      ((hpair L₀ hL₀ L hL) (hmin L hL)).1⟩)
    (fun L hL L' hL' _ => by
      rcases le_total (latIdx K D m L) (latIdx K D m L') with h | h
      · exact Or.inr ((hpair L hL L' hL') h).1
      · exact Or.inl ((hpair L' hL' L hL) h).1)
  have hdeg₁ : matDeg K D m g₁ = j + s₀ := by
    have := latIdx_latMap (K := K) hm g₁ 0
    rw [hg₁, add_zero] at this
    linarith
  set g := g₁ * shift K D m ^ (-s₀)
  have hgs : ∀ s : ℤ, latMap m ↑g (stdLattice K D m s) =
      latMap m ↑g₁ (stdLattice K D m (s - s₀)) := fun s => by
    rw [Units.val_mul, latMap_mul, latMap_shift_zpow_stdLattice, sub_eq_add_neg]
  have hdeg : matDeg K D m g = j := by
    have h1 := latIdx_latMap (K := K) hm g 0
    rw [hgs, latIdx_latMap hm, hdeg₁, add_zero] at h1
    linarith
  -- every member of `𝓛` is `g Λ_s` with `s = idx L - j`
  have hmem : ∀ L ∈ 𝓛, L = latMap m ↑g (stdLattice K D m (latIdx K D m L - j)) := by
    intro L hL
    obtain ⟨s', -, hs'⟩ := hg₁𝓛 L hL
    have hi := latIdx_latMap (K := K) hm g₁ s'
    rw [← hs', hdeg₁] at hi
    have e : latIdx K D m L - j - s₀ = (s' : ℤ) := by linarith
    rw [hgs, e, ← hs']
  have hchain : latticeChainOf K D m t g = 𝓛 := by
    ext L
    rw [latticeChainOf, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [← himg] at hs
      obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hs
      rw [← hmem L' hL']
      exact hL'
    · intro hL
      exact ⟨_, hidx L hL, (hmem L hL).symm⟩
  refine ⟨g, ?_, hdeg, hchain⟩
  rw [conj_mem_parahoricOrder_iff]
  intro s hs
  have : latMap m ↑g (stdLattice K D m s) ∈ 𝓛 := by
    rw [← hchain]
    exact Finset.mem_image_of_mem _ hs
  exact (hstab _ this).2

theorem matDeg_eq_zero_of_mem_parahoricUnits (hm : 0 < m) {t : Finset ℤ} (htne : t.Nonempty)
    {p : (Matrix (Fin m) (Fin m) D)ˣ} (hp : p ∈ parahoricUnits K D m t) :
    matDeg K D m p = 0 := by
  obtain ⟨s, hs⟩ := htne
  have h := latIdx_latMap (K := K) hm p s
  rw [(mem_parahoricUnits.mp hp) s hs] at h
  have h' := latIdx_latMap (K := K) hm (1 : (Matrix (Fin m) (Fin m) D)ˣ) s
  rw [Units.val_one, latMap_one, matDeg_one, zero_add] at h'
  linarith

/-- For `m > 0`, a nonempty type `t` and a chain in `stableChains K D m Y j t`, the elements `g`
of degree `j` with `g⁻¹ Y g ∈ 𝔄_t` and `{g Λ_s : s ∈ t}` equal to that chain form one left coset
`g₀ P_t`. -/
theorem setOf_latticeChainOf_eq (hm : 0 < m) {j : ℤ} {t : Finset ℤ} (htne : t.Nonempty)
    {𝓛 : Finset (AddSubgroup (Fin m → D))} (h𝓛 : 𝓛 ∈ stableChains K D m Y j t) :
    ∃ g₀ : (Matrix (Fin m) (Fin m) D)ˣ,
      {g | ((g⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * Y *
      (g : Matrix (Fin m) (Fin m) D) ∈ parahoricOrder K D m t ∧ matDeg K D m g = j ∧
        latticeChainOf K D m t g = 𝓛} =
        g₀ • (parahoricUnits K D m t : Set (Matrix (Fin m) (Fin m) D)ˣ) := by
  classical
  obtain ⟨g₀, hg₀, hdeg₀, hchain₀⟩ := exists_latticeChainOf_eq hm htne h𝓛
  refine ⟨g₀, Set.ext fun g => ⟨fun ⟨hg, hdeg, hchain⟩ => ?_, fun hg => ?_⟩⟩
  · rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, mem_parahoricUnits]
    intro s hs
    have hgs : latMap m ↑g (stdLattice K D m s) ∈ latticeChainOf K D m t g₀ := by
      rw [hchain₀, ← hchain]
      exact Finset.mem_image_of_mem _ hs
    obtain ⟨s', hs', he⟩ := Finset.mem_image.mp hgs
    have hi := congrArg (latIdx K D m) he
    rw [latIdx_latMap hm, latIdx_latMap hm, hdeg, hdeg₀] at hi
    have hss : s' = s := by linarith
    rw [hss] at he
    rw [Units.val_mul, latMap_mul, ← he, latMap_inv_latMap]
  · obtain ⟨p, hp, rfl⟩ := hg
    show g₀ * p ∈ _
    rw [SetLike.mem_coe] at hp
    have hpL : ∀ s ∈ t, latMap m ↑(g₀ * p) (stdLattice K D m s) =
        latMap m ↑g₀ (stdLattice K D m s) := fun s hs => by
      rw [Units.val_mul, latMap_mul, (mem_parahoricUnits.mp hp) s hs]
    refine ⟨?_, ?_, ?_⟩
    · rw [conj_mem_parahoricOrder_iff] at hg₀ ⊢
      intro s hs
      rw [hpL s hs]
      exact hg₀ s hs
    · rw [matDeg_mul hm, matDeg_eq_zero_of_mem_parahoricUnits hm htne hp, add_zero, hdeg₀]
    · rw [← hchain₀, latticeChainOf, latticeChainOf]
      exact Finset.image_congr fun s hs => hpL s hs

end Langlands.CentralDivision
