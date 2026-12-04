import Langlands.Covering.KazhdanPatterson.KPLeviWeylIntersections

/-!
# Intersections of standard Levis and parabolics for a minimal permutation

For a minimal representative `w` of `W_J \ W / W_I`, the roots `I_w = vanishingRoots I J w`
give the standard Levi `M_{I_w} = M_I ∩ w⁻¹ M_J w`, and `J_w = conjugateRoots I_w w` gives
`w M_{I_w} w⁻¹ = w M_I w⁻¹ ∩ M_J`. This file proves these identities and the parabolic and
radical intersections used for the geometric lemma at an arbitrary orbit.
-/

namespace Langlands.KazhdanPatterson

open GeneralLinear Geometric

variable {r : ℕ} {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}

/-- Blocks of the vanishing roots, one direction: two coordinates in one block of
`vanishingRoots I J w` lie in one `I`-block, and `w` sends them into one `J`-block. -/
theorem kpBlock_vanishingRoots_of_eq {a b : Fin r}
    (h : kpBlock (vanishingRoots I J w) a = kpBlock (vanishingRoots I J w) b) :
    kpBlock I a = kpBlock I b ∧ kpBlock J (w a) = kpBlock J (w b) := by
  refine ⟨kpBlock_eq_of_subset vanishingRoots_subset h, ?_⟩
  wlog hle : a ≤ b generalizing a b
  · exact (this h.symm (le_of_not_ge hle)).symm
  have hch := (kpBlock_eq_iff_of_le _ hle).mp h
  apply eq_of_chain (fun z => kpBlock J (w z)) hle
  intro c h1 h2
  exact (Finset.mem_filter.mp (hch c h1 h2)).2

/-- Blocks of the vanishing roots for a minimal representative: two coordinates lie in one
block of `vanishingRoots I J w` exactly when they lie in one `I`-block and `w` sends them into
one `J`-block. -/
theorem kpBlock_vanishingRoots_iff
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) (a b : Fin r) :
    kpBlock (vanishingRoots I J w) a = kpBlock (vanishingRoots I J w) b ↔
      kpBlock I a = kpBlock I b ∧ kpBlock J (w a) = kpBlock J (w b) := by
  refine ⟨kpBlock_vanishingRoots_of_eq, ?_⟩
  rintro ⟨hI, hJ⟩
  wlog hle : a ≤ b generalizing a b
  · exact (this b a hI.symm hJ.symm (le_of_not_ge hle)).symm
  rw [kpBlock_eq_iff_of_le _ hle]
  intro c h1 h2
  refine Finset.mem_filter.mpr ⟨(kpBlock_eq_iff_of_le I hle).mp hI c h1 h2, ?_⟩
  have hal : a ≤ rootLow c := Fin.le_def.mpr h1
  have hah : a ≤ rootHigh c := Fin.le_def.mpr (show a.val ≤ c.val + 1 by omega)
  have hlb : rootLow c ≤ b := Fin.le_def.mpr (show c.val ≤ b.val by omega)
  have hhb : rootHigh c ≤ b := Fin.le_def.mpr (show c.val + 1 ≤ b.val by omega)
  have hIl : kpBlock I a = kpBlock I (rootLow c) := kpBlock_eq_of_between I hal hlb hI
  have hIh : kpBlock I a = kpBlock I (rootHigh c) := kpBlock_eq_of_between I hah hhb hI
  have hIlb : kpBlock I (rootLow c) = kpBlock I b := hIl.symm.trans hI
  have hIhb : kpBlock I (rootHigh c) = kpBlock I b := hIh.symm.trans hI
  have e1 := kpBlock_eq_of_between J (IsMinimalRepresentative.le_of_le hw hIl hal)
    (IsMinimalRepresentative.le_of_le hw hIlb hlb) hJ
  have e2 := kpBlock_eq_of_between J (IsMinimalRepresentative.le_of_le hw hIh hah)
    (IsMinimalRepresentative.le_of_le hw hIhb hhb) hJ
  exact e1.symm.trans e2

/-- A minimal representative of `W_J \ W / W_I` is also minimal for the vanishing roots. -/
theorem isMinimalRepresentative_vanishingRoots
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w) :
    IsMinimalRepresentative (kpRootShape r (vanishingRoots I J w)) (kpRootShape r J) w := by
  refine ⟨fun i a b hab => ?_, hw.2⟩
  have hlt : (kpRootShape r (vanishingRoots I J w)).index i a <
      (kpRootShape r (vanishingRoots I J w)).index i b :=
    Geometric.index_strictMono _ _ hab
  have hblk : kpBlock (vanishingRoots I J w) ((kpRootShape r (vanishingRoots I J w)).index i a) =
      kpBlock (vanishingRoots I J w) ((kpRootShape r (vanishingRoots I J w)).index i b) := by
    rw [kpBlock, kpBlock, Geometric.blockIndex_index, Geometric.blockIndex_index]
  exact IsMinimalRepresentative.lt_of_lt hw (kpBlock_eq_of_subset vanishingRoots_subset hblk) hlt

/-- The permutation `w` carries the blocks of the vanishing roots into `J`-blocks. -/
theorem blocksInto_vanishingRoots : BlocksInto (vanishingRoots I J w) J w :=
  fun _ _ h => (kpBlock_vanishingRoots_of_eq h).2

/-- The roots `J_w = conjugateRoots (vanishingRoots I J w) w` lie in `J`. -/
theorem conjugateRoots_vanishingRoots_subset :
    conjugateRoots (vanishingRoots I J w) w ⊆ J :=
  conjugateRoots_subset blocksInto_vanishingRoots

variable {R : Type*} [CommRing R]

/-- `M_{I_w} = M_I ∩ w⁻¹ M_J w` for the vanishing roots `I_w` of a minimal representative. -/
theorem mem_vanishingRoots_levi_iff
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    (g : GeneralLinear r R) :
    g ∈ (kpRootShape r (vanishingRoots I J w)).leviSubgroup R ↔
      g ∈ (kpRootShape r I).leviSubgroup R ∧
        permutation r R w * g * (permutation r R w)⁻¹ ∈ (kpRootShape r J).leviSubgroup R := by
  simp only [mem_kpLevi_iff]
  constructor
  · intro h
    refine ⟨fun a b hab => h a b fun he => hab (kpBlock_vanishingRoots_of_eq he).1, ?_⟩
    intro x y hxy
    obtain ⟨a, rfl⟩ := w.surjective x
    obtain ⟨b, rfl⟩ := w.surjective y
    rw [permutation_conj_entry]
    exact h a b fun he => hxy (kpBlock_vanishingRoots_of_eq he).2
  · rintro ⟨hI, hJ⟩ a b hab
    rw [Ne, kpBlock_vanishingRoots_iff hw, not_and_or] at hab
    rcases hab with hab | hab
    · exact hI a b hab
    · have := hJ (w a) (w b) hab
      rwa [permutation_conj_entry] at this

/-- For an element of `M_J`, the conjugate `w⁻¹ g w` lies in `P_I` exactly when `g` lies in
the standard parabolic with roots `J_w = conjugateRoots (vanishingRoots I J w) w`. -/
theorem conj_mem_parabolic_iff_of_levi_vanishingRoots
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    {g : GeneralLinear r R} (hg : g ∈ (kpRootShape r J).leviSubgroup R) :
    (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).parabolic R ↔
      g ∈ (kpRootShape r (conjugateRoots (vanishingRoots I J w) w)).parabolic R := by
  rw [← conj_mem_parabolic_iff_of_levi (isMinimalRepresentative_vanishingRoots hw)
    blocksInto_vanishingRoots hg]
  rw [mem_kpParabolic_iff, mem_kpParabolic_iff]
  simp only [permutation_inv_conj_entry]
  constructor
  · intro h a b hab
    have hba : b < a := lt_of_kpBlock_lt _ hab
    by_cases hJ : kpBlock J (w a) = kpBlock J (w b)
    · have hI : kpBlock I a ≠ kpBlock I b := fun he =>
        ne_of_lt hab ((kpBlock_vanishingRoots_iff hw b a).mpr ⟨he.symm, hJ.symm⟩)
      exact h a b (kpBlock_lt_of_lt_of_ne I hba (Ne.symm hI))
    · exact (mem_kpLevi_iff J g).mp hg _ _ hJ
  · intro h a b hab
    have hba : b < a := lt_of_kpBlock_lt _ hab
    have hne : kpBlock (vanishingRoots I J w) b ≠ kpBlock (vanishingRoots I J w) a :=
      fun he => ne_of_lt hab (kpBlock_vanishingRoots_of_eq he).1
    exact h a b (kpBlock_lt_of_lt_of_ne _ hba hne)

/-- An element of `U_J` whose conjugate `w⁻¹ u w` lies in `P_I` is conjugated into the radical
`U_{I_w}` of the vanishing roots. -/
theorem conj_mem_vanishingRoots_unipotent_of_unipotent
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    {u : GeneralLinear r R} (hu : u ∈ (kpRootShape r J).unipotentSubgroup R)
    (huI : (permutation r R w)⁻¹ * u * permutation r R w ∈ (kpRootShape r I).parabolic R) :
    (permutation r R w)⁻¹ * u * permutation r R w ∈
      (kpRootShape r (vanishingRoots I J w)).unipotentSubgroup R := by
  rw [mem_kpUnipotent_iff] at hu ⊢
  rw [mem_kpParabolic_iff] at huI
  intro a b hab
  by_cases hJ : kpBlock J (w b) ≤ kpBlock J (w a)
  · rw [permutation_inv_conj_entry, hu _ _ hJ]
    simp
  · have hJlt := lt_of_not_ge hJ
    have hab' : a ≠ b := fun h => by rw [h] at hJlt; exact lt_irrefl _ hJlt
    rcases hab.lt_or_eq with hlt | heq
    · have hba : b < a := lt_of_kpBlock_lt _ hlt
      by_cases hI : kpBlock I a = kpBlock I b
      · exfalso
        have := IsMinimalRepresentative.lt_of_lt hw hI.symm hba
        exact absurd (kpBlock_monotone J this.le) hJ
      · rw [huI a b (kpBlock_lt_of_lt_of_ne I hba (Ne.symm hI)), ite_eq_right hab']
    · exact absurd (le_of_eq (kpBlock_vanishingRoots_of_eq heq).2) hJ

/-- An element of `M_J` in the radical with roots `J_w = conjugateRoots (vanishingRoots I J w) w`
is conjugated by `w⁻¹` into `U_I`. -/
theorem conj_mem_unipotent_of_conjugateRoots_vanishingRoots
    (hw : IsMinimalRepresentative (kpRootShape r I) (kpRootShape r J) w)
    {g : GeneralLinear r R}
    (hg : g ∈ (kpRootShape r (conjugateRoots (vanishingRoots I J w) w)).unipotentSubgroup R)
    (hgJ : g ∈ (kpRootShape r J).leviSubgroup R) :
    (permutation r R w)⁻¹ * g * permutation r R w ∈ (kpRootShape r I).unipotentSubgroup R := by
  have hw' := isMinimalRepresentative_vanishingRoots hw
  rw [mem_kpUnipotent_iff] at hg ⊢
  intro a b hab
  rw [permutation_inv_conj_entry]
  by_cases hJ : kpBlock J (w a) = kpBlock J (w b)
  · have hle : kpBlock (conjugateRoots (vanishingRoots I J w) w) (w b) ≤
        kpBlock (conjugateRoots (vanishingRoots I J w) w) (w a) := by
      rcases hab.lt_or_eq with hlt | heq
      · have hba : b < a := lt_of_kpBlock_lt _ hlt
        exact kpBlock_monotone _
          ((IsMinimalRepresentative.lt_iff_of_kpBlock_eq hw hJ.symm).mpr hba).le
      · apply le_of_eq
        rw [kpBlock_conjugateRoots_iff hw' blocksInto_vanishingRoots]
        simpa using (kpBlock_vanishingRoots_iff hw b a).mpr ⟨heq, hJ.symm⟩
    rw [hg _ _ hle]
    simp
  · have hab' : a ≠ b := by
      rintro rfl
      exact hJ rfl
    rw [(mem_kpLevi_iff J g).mp hgJ _ _ hJ, ite_eq_right hab']

end Langlands.KazhdanPatterson
