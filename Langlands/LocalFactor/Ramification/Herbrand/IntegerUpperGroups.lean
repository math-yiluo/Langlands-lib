import Langlands.LocalFactor.Ramification.Herbrand.LocalAbsoluteImageProof

/-!
# Upper ramification groups at integer lower indices

For a finite extension with its Herbrand functions `φ` and `ψ = φ⁻¹`, the upper group
`G^v = G_{⌈ψ v⌉}` is a lower group with integer index. The right limit
`⨆_{w > v} G^w` is the lower group `G_{⌊ψ v⌋ + 1}`, attained at `w = φ (⌊ψ v⌋ + 1)`
(Serre, *Local Fields*, Chapter IV, §3).

For a nonarchimedean local field `K` with separable closure `Ω` and a finite Galois
subextension `L`, restriction to `L` carries the absolute group `G^v` (`v ≥ -1`) onto
`Gal(L/K)^v = Gal(L/K)_{⌈ψ v⌉}` (`Wintenberger.localAbsoluteUpperFiniteImage`), the
closure of `⨆_{w > v} G^w` onto `Gal(L/K)_{⌊ψ v⌋ + 1}` (`absoluteUpperClosedRightImage`), and
in particular wild inertia onto `Gal(L/K)_1`. The subgroups of wild inertia cut out by a
lower group `Gal(L/K)_j` with `j ≥ 1` restrict onto that lower group.
-/

noncomputable section

namespace Langlands.Ramification.Local

section Supplied

variable {K₀ L : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [Field L]
  [Algebra K₀ L] (T : LocalField.TopologicalData K₀ L) (K : Type*) [Field K] [Algebra K₀ K]
  [Algebra K L] [IsScalarTower K₀ K L]

theorem lowerRamificationGroupInt_eq_bot_of_cutoff [FiniteDimensional K₀ L] {j : ℤ}
    (hj : (ramificationCutoff T K : ℤ) ≤ j) : lowerRamificationGroupInt T K j = ⊥ := by
  have h := lowerRamificationGroupReal_eq_bot_of_cutoff T K (u := (j : ℝ)) (by exact_mod_cast hj)
  rwa [lowerRamificationGroupReal_int] at h

variable [FiniteDimensional K₀ L]

theorem upperRamificationGroup_herbrandPhi_int (j : ℤ) :
    upperRamificationGroup T K (herbrandPhi T K j) = lowerRamificationGroupInt T K j := by
  rw [upperRamificationGroup_phi, lowerRamificationGroupReal_int]

/-- For `v < w`, the integer `⌊ψ v⌋ + 1` is at most `⌈ψ w⌉`. -/
theorem floor_herbrandPsi_add_one_le_ceil {v w : ℝ} (hw : v < w) :
    ⌊herbrandPsi T K v⌋ + 1 ≤ ⌈herbrandPsi T K w⌉ := by
  have h1 : herbrandPsi T K v < herbrandPsi T K w := herbrandPsi_strictMono T K hw
  have h2 : ((⌊herbrandPsi T K v⌋ : ℤ) : ℝ) < (⌈herbrandPsi T K w⌉ : ℤ) :=
    (Int.floor_le _).trans_lt (h1.trans_le (Int.le_ceil _))
  exact Int.add_one_le_iff.2 (by exact_mod_cast h2)

theorem lt_herbrandPhi_floor_herbrandPsi_add_one (v : ℝ) :
    v < herbrandPhi T K ((⌊herbrandPsi T K v⌋ + 1 : ℤ) : ℝ) := by
  have h := herbrandPhi_strictMono T K (Int.lt_floor_add_one (herbrandPsi T K v))
  rw [herbrandPhi_herbrandPsi] at h
  exact_mod_cast h

/-- The right limit of the upper filtration at `v` is the lower group of index
`⌊ψ v⌋ + 1`. -/
theorem iSup_upperRamificationGroup_gt (v : ℝ) :
    ⨆ (w : ℝ) (_ : v < w), upperRamificationGroup T K w =
      lowerRamificationGroupInt T K (⌊herbrandPsi T K v⌋ + 1) := by
  apply le_antisymm
  · refine iSup₂_le fun w hw => ?_
    rw [upperRamificationGroup_eq_lower]
    exact lowerRamificationGroupInt_antitone T K (floor_herbrandPsi_add_one_le_ceil T K hw)
  · rw [← upperRamificationGroup_herbrandPhi_int]
    exact le_iSup₂ (f := fun w (_ : v < w) => upperRamificationGroup T K w) _
      (lt_herbrandPhi_floor_herbrandPsi_add_one T K v)

end Supplied

section LocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  (L : FiniteGaloisIntermediateField K Ω)

omit [IsSepClosure K Ω] in
theorem localUpperRamificationGroup_eq_lowerInt (v : ℝ) :
    localUpperRamificationGroup K L v =
      lowerRamificationGroupInt (localTopologicalData K L) K
        ⌈herbrandPsi (localTopologicalData K L) K v⌉ :=
  rfl

omit [IsSepClosure K Ω] in
theorem iSup_localUpperRamificationGroup_gt (v : ℝ) :
    ⨆ (w : ℝ) (_ : v < w), localUpperRamificationGroup K L w =
      lowerRamificationGroupInt (localTopologicalData K L) K
        (⌊herbrandPsi (localTopologicalData K L) K v⌋ + 1) :=
  iSup_upperRamificationGroup_gt (localTopologicalData K L) K v

/-- Restriction carries `G^v` onto `Gal(L/K)_{⌈ψ v⌉}` for `v ≥ -1`. -/
theorem map_localAbsoluteUpperRamificationGroup {v : ℝ} (hv : -1 ≤ v) :
    (localAbsoluteUpperRamificationGroup K Ω v).map
        (absoluteFiniteRestriction K Ω L).toMonoidHom =
      lowerRamificationGroupInt (localTopologicalData K L) K
        ⌈herbrandPsi (localTopologicalData K L) K v⌉ :=
  Wintenberger.localAbsoluteUpperFiniteImage K Ω L v hv

/-- Restriction carries the closure of `⨆_{w > v} G^w` onto `Gal(L/K)_{⌊ψ v⌋ + 1}` for
`v ≥ -1`. -/
theorem map_closure_iSup_localAbsoluteUpperRamificationGroup {v : ℝ} (hv : -1 ≤ v) :
    ((⨆ (w : ℝ) (_ : v < w), localAbsoluteUpperRamificationGroup K Ω w).topologicalClosure).map
        (absoluteFiniteRestriction K Ω L).toMonoidHom =
      lowerRamificationGroupInt (localTopologicalData K L) K
        (⌊herbrandPsi (localTopologicalData K L) K v⌋ + 1) :=
  (absoluteUpperClosedRightImage K Ω L v hv).trans (iSup_localUpperRamificationGroup_gt K Ω L v)

theorem localWildInertia_eq_closure :
    localWildInertia K Ω =
      (⨆ (w : ℝ) (_ : 0 < w), localAbsoluteUpperRamificationGroup K Ω w).topologicalClosure :=
  rfl

/-- Restriction carries wild inertia onto the first lower group `Gal(L/K)_1`. -/
theorem map_localWildInertia :
    (localWildInertia K Ω).map (absoluteFiniteRestriction K Ω L).toMonoidHom =
      lowerRamificationGroupInt (localTopologicalData K L) K 1 := by
  rw [localWildInertia_eq_closure, map_closure_iSup_localAbsoluteUpperRamificationGroup K Ω L
    (by norm_num), herbrandPsi_zero, Int.floor_zero, zero_add]

theorem closure_iSup_localAbsoluteUpperRamificationGroup_le_localWildInertia {v : ℝ}
    (hv : 0 ≤ v) :
    (⨆ (w : ℝ) (_ : v < w), localAbsoluteUpperRamificationGroup K Ω w).topologicalClosure ≤
      localWildInertia K Ω := by
  rw [localWildInertia_eq_closure]
  exact Subgroup.topologicalClosure_mono
    (iSup₂_mono' fun w hw => ⟨w, hv.trans_lt hw, le_rfl⟩)

/-- The elements of wild inertia whose restriction lies in `Gal(L/K)_j`, `j ≥ 1`, restrict
onto `Gal(L/K)_j`. -/
theorem map_localWildInertia_inf_comap_lowerInt {j : ℤ} (hj : 1 ≤ j) :
    (localWildInertia K Ω ⊓
        (lowerRamificationGroupInt (localTopologicalData K L) K j).comap
          (absoluteFiniteRestriction K Ω L).toMonoidHom).map
        (absoluteFiniteRestriction K Ω L).toMonoidHom =
      lowerRamificationGroupInt (localTopologicalData K L) K j := by
  refine le_antisymm ((Subgroup.map_mono inf_le_right).trans (Subgroup.map_comap_le _ _)) ?_
  intro x hx
  have hx1 : x ∈ (localWildInertia K Ω).map (absoluteFiniteRestriction K Ω L).toMonoidHom := by
    rw [map_localWildInertia]
    exact lowerRamificationGroupInt_antitone _ K hj hx
  obtain ⟨p, hp, rfl⟩ := hx1
  exact ⟨p, ⟨hp, hx⟩, rfl⟩

end LocalField

end Langlands.Ramification.Local
