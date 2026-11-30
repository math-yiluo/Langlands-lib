# Upper ramification groups at integer lower indices

Serre, *Local Fields*, Chapter IV, §3, pp. 73–75. Let `L/K` be a finite extension with Herbrand
functions `φ` and `ψ = φ⁻¹`. The lower filtration jumps only at integers, `G_u = G_⌈u⌉`, and the
upper filtration is `G^v = G_{ψ(v)}` (p. 74). So every upper group is a lower group with
integer index.

## The supplied finite filtration

For the Library's general finite data (`LocalField.TopologicalData`):

- `lowerRamificationGroupInt_eq_bot_of_cutoff`: the integer lower groups vanish from the
  cutoff index `ramificationCutoff T K` on.
- `upperRamificationGroup_herbrandPhi_int`: `G^{φ(j)} = G_j` for an integer `j`.
- `floor_herbrandPsi_add_one_le_ceil`: `⌊ψ v⌋ + 1 ≤ ⌈ψ w⌉` for `v < w`, because `ψ` is
  strictly increasing. `lt_herbrandPhi_floor_herbrandPsi_add_one`: `v < φ(⌊ψ v⌋ + 1)`.
- `iSup_upperRamificationGroup_gt`: the right limit of the upper filtration at `v` is a lower
  group, `⨆_{w > v} G^w = G_{⌊ψ v⌋ + 1}`. Each `G^w` with `w > v` lies in it by the first
  inequality above, and the value is attained at `w = φ(⌊ψ v⌋ + 1) > v`.

## Local fields

For a nonarchimedean local field `K`, a separable closure `Ω` and a finite Galois
subextension `L`, with absolute upper groups `G^v = localAbsoluteUpperRamificationGroup K Ω v`
and restriction `res_L = absoluteFiniteRestriction K Ω L`:

- `localUpperRamificationGroup_eq_lowerInt`: `Gal(L/K)^v` is, by definition, the integer lower
  group `Gal(L/K)_{⌈ψ v⌉}`. `iSup_localUpperRamificationGroup_gt`:
  `⨆_{w > v} Gal(L/K)^w = Gal(L/K)_{⌊ψ v⌋ + 1}`.
- `map_localAbsoluteUpperRamificationGroup`: for `v ≥ -1`, `res_L` carries `G^v` onto
  `Gal(L/K)_{⌈ψ v⌉}`. This is `Wintenberger.localAbsoluteUpperFiniteImage`.
- `map_closure_iSup_localAbsoluteUpperRamificationGroup`: for `v ≥ -1`, `res_L` carries the
  closure of `⨆_{w > v} G^w` onto `Gal(L/K)_{⌊ψ v⌋ + 1}`. This combines
  `absoluteUpperClosedRightImage` with the right-limit formula above.
- `localWildInertia_eq_closure` unfolds wild inertia `P` as the closure of `⨆_{w > 0} G^w`.
  `map_localWildInertia`: `res_L` carries `P` onto `Gal(L/K)_1`, the case `v = 0`, since
  `ψ 0 = 0`.
- `closure_iSup_localAbsoluteUpperRamificationGroup_le_localWildInertia`: the closure of
  `⨆_{w > v} G^w` lies in `P` for `v ≥ 0`. The inclusion `G^v ≤ P` for `v > 0` is
  `localAbsoluteUpperRamificationGroup_le_localWildInertia` of
  `Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute`.
- `map_localWildInertia_inf_comap_lowerInt`: for an integer `j ≥ 1`, the elements of `P`
  whose restriction lies in `Gal(L/K)_j` restrict onto `Gal(L/K)_j`. This holds because
  `Gal(L/K)_j ≤ Gal(L/K)_1 = res_L(P)`.
