import Langlands.Correspondence.Laumon.LadicSwanFiniteLevelSum
import Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension

/-!
# Wild inertia and finite-level lower groups of a finite subextension

Let `K₁ / K` be a finite extension of nonarchimedean local fields inside a common separable
closure `Ω`, so that `Gal(Ω/K₁)` is a subgroup of `Gal(Ω/K)` through restriction of scalars.
For a finite Galois level `M ⊇ K₁` of `Ω/K`, the lower ramification groups of `M/K₁` are those
of `M/K` intersected with `Gal(M/K₁)` (Serre, *Local Fields*, IV §1, Proposition 2), each
computed in the canonical realization of `M` over its own base
(`levelRestriction_mem_lowerRamificationGroup_iff`). Since wild inertia is the subgroup of the
elements restricting into the first lower group at every finite level
(`absoluteUpperWildInertia`), this gives `P_K ∩ Gal(Ω/K₁) = P_{K₁}` for the wild inertia
groups, and the analogous identity for the finite-level groups `P_j = P ∩ res_M⁻¹ (G_j)` of
`Langlands.Correspondence.Laumon.SlopesFiniteLevel`.
-/

noncomputable section

universe uK uK₁ uΩ

open Langlands.LocalGalois.SepClosed

namespace Langlands.Ramification.Local

section Restriction

variable {F : Type*} [Field F] {Ω : Type*} [Field Ω] [Algebra F Ω]

/-- If the restriction of `σ` to a finite Galois level `M` lies in the image of a subgroup
`P`, so does its restriction to every smaller level `N`. -/
theorem absoluteFiniteRestriction_mem_map_of_le (P : Subgroup (Ω ≃ₐ[F] Ω))
    {N M : FiniteGaloisIntermediateField F Ω} (hNM : N ≤ M) {σ : Ω ≃ₐ[F] Ω}
    (hσ : absoluteFiniteRestriction F Ω M σ ∈
      P.map (absoluteFiniteRestriction F Ω M).toMonoidHom) :
    absoluteFiniteRestriction F Ω N σ ∈
      P.map (absoluteFiniteRestriction F Ω N).toMonoidHom := by
  obtain ⟨τ, hτ, he⟩ := hσ
  refine ⟨τ, hτ, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  have hx : (x : Ω) ∈ M.toIntermediateField :=
    (FiniteGaloisIntermediateField.le_iff _ _).mp hNM x.property
  have he' := congrArg (fun g : Gal(M/F) => (g ⟨x, hx⟩ : Ω)) he
  change (absoluteFiniteRestriction F Ω M τ ⟨x, hx⟩ : Ω) =
    (absoluteFiniteRestriction F Ω M σ ⟨x, hx⟩ : Ω) at he'
  change (absoluteFiniteRestriction F Ω N τ x : Ω) = (absoluteFiniteRestriction F Ω N σ x : Ω)
  rw [absoluteFiniteRestriction_apply_coe, absoluteFiniteRestriction_apply_coe] at he' ⊢
  exact he'

end Restriction

section Subextension

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {K₁ : Type uK₁} [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] [Algebra K K₁] [ValuativeExtension K K₁]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [Algebra K₁ Ω] [IsScalarTower K K₁ Ω]
  [IsSepClosure K Ω] [IsSepClosure K₁ Ω]

/-- For a finite Galois level `M ⊇ K₁` of `Ω/K` and `τ ∈ Gal(Ω/K₁)`, the restriction of `τ`
to `M` lies in the lower group `G_i(M/K)` exactly when its restriction to `M` viewed over
`K₁` lies in `G_i(M/K₁)`. -/
theorem absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroup_iff
    {M : FiniteGaloisIntermediateField K Ω}
    (h : ∀ x : K₁, algebraMap K₁ Ω x ∈ M.toIntermediateField) (τ : Ω ≃ₐ[K₁] Ω) (i : ℕ) :
    absoluteFiniteRestriction K Ω M (AlgEquiv.restrictScalars K τ) ∈
        lowerRamificationGroup (localTopologicalData K M) K i ↔
      absoluteFiniteRestriction K₁ Ω (extendFiniteGalois h) τ ∈
        lowerRamificationGroup (localTopologicalData K₁ (extendFiniteGalois h)) K₁ i := by
  rw [← levelRestriction_absoluteFiniteRestriction h τ]
  exact levelRestriction_mem_lowerRamificationGroup_iff h _ i

/-- The integer-indexed form of
`absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroup_iff`. -/
theorem absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroupInt_iff
    {M : FiniteGaloisIntermediateField K Ω}
    (h : ∀ x : K₁, algebraMap K₁ Ω x ∈ M.toIntermediateField) (τ : Ω ≃ₐ[K₁] Ω) (j : ℤ) :
    absoluteFiniteRestriction K Ω M (AlgEquiv.restrictScalars K τ) ∈
        lowerRamificationGroupInt (localTopologicalData K M) K j ↔
      absoluteFiniteRestriction K₁ Ω (extendFiniteGalois h) τ ∈
        lowerRamificationGroupInt (localTopologicalData K₁ (extendFiniteGalois h)) K₁ j := by
  by_cases hj : j < 0
  · simp only [lowerRamificationGroupInt_of_neg _ _ hj, Subgroup.mem_top]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hj)
    rw [lowerRamificationGroupInt_natCast, lowerRamificationGroupInt_natCast]
    exact absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroup_iff h τ n

omit [IsSepClosure K₁ Ω] in
/-- Restriction to a finite Galois level carries wild inertia onto the first lower group. -/
theorem map_localWildInertia_eq_lowerRamificationGroup_one (L : FiniteGaloisIntermediateField K Ω) :
    (localWildInertia K Ω).map (absoluteFiniteRestriction K Ω L).toMonoidHom =
      lowerRamificationGroup (localTopologicalData K L) K 1 := by
  rw [map_localWildInertia, ← lowerRamificationGroupInt_natCast, Nat.cast_one]

variable [FiniteDimensional K K₁]

/-- **Wild inertia of a finite subextension.** An automorphism of `Ω` over `K₁` lies in the
wild inertia of `K₁` if and only if, viewed over `K`, it lies in the wild inertia of `K`. -/
theorem restrictScalars_mem_localWildInertia_iff (τ : Ω ≃ₐ[K₁] Ω) :
    AlgEquiv.restrictScalars K τ ∈ localWildInertia K Ω ↔ τ ∈ localWildInertia K₁ Ω := by
  have hK := absoluteUpperWildInertia K Ω
  have hK₁ := absoluteUpperWildInertia K₁ Ω
  unfold AbsoluteUpperWildInertia at hK hK₁
  constructor
  · intro hτ
    rw [hK₁, Subgroup.mem_iInf]
    intro N
    obtain ⟨M, h, -, hNM⟩ := exists_finiteGalois_ge (⊥ : FiniteGaloisIntermediateField K Ω) N
    rw [hK, Subgroup.mem_iInf] at hτ
    have h1 := (absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroup_iff
      h τ 1).mp (hτ M)
    rw [← map_localWildInertia_eq_lowerRamificationGroup_one] at h1
    rw [Subgroup.mem_comap, ← map_localWildInertia_eq_lowerRamificationGroup_one]
    exact absoluteFiniteRestriction_mem_map_of_le _ hNM h1
  · intro hτ
    rw [hK, Subgroup.mem_iInf]
    intro L
    obtain ⟨M, h, hLM, -⟩ := exists_finiteGalois_ge L (⊥ : FiniteGaloisIntermediateField K₁ Ω)
    rw [hK₁, Subgroup.mem_iInf] at hτ
    have h1 := (absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroup_iff
      h τ 1).mpr (hτ (extendFiniteGalois h))
    rw [← map_localWildInertia_eq_lowerRamificationGroup_one] at h1
    rw [Subgroup.mem_comap, ← map_localWildInertia_eq_lowerRamificationGroup_one]
    exact absoluteFiniteRestriction_mem_map_of_le _ hLM h1

/-- `P_K ∩ Gal(Ω/K₁) = P_{K₁}`. -/
theorem comap_restrictScalarsHom_localWildInertia :
    (localWildInertia K Ω).comap (AlgEquiv.restrictScalarsHom K) = localWildInertia K₁ Ω := by
  ext τ
  exact restrictScalars_mem_localWildInertia_iff τ

end Subextension

end Langlands.Ramification.Local

namespace Langlands.Henniart.Laumon

open Langlands.Ramification.Local

/-- The finite-level groups `P_j = P ∩ res_L⁻¹ (G_j)` are normal. -/
instance finiteLevelLowerGroup_normal {K : Type uK} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {Ω : Type uΩ} [Field Ω] [Algebra K Ω]
    [IsSepClosure K Ω] (L : FiniteGaloisIntermediateField K Ω) (j : ℤ) :
    (finiteLevelLowerGroup K Ω L j).Normal := by
  unfold finiteLevelLowerGroup
  infer_instance

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {K₁ : Type uK₁} [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] [Algebra K K₁] [ValuativeExtension K K₁]
  [FiniteDimensional K K₁]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [Algebra K₁ Ω] [IsScalarTower K K₁ Ω]
  [IsSepClosure K Ω] [IsSepClosure K₁ Ω]

/-- For a finite Galois level `M ⊇ K₁` of `Ω/K`, the finite-level group
`P_j = P_K ∩ res_M⁻¹ (G_j(M/K))` meets `Gal(Ω/K₁)` in the finite-level group
`P_{K₁} ∩ res_M⁻¹ (G_j(M/K₁))` of `K₁`. -/
theorem comap_restrictScalarsHom_finiteLevelLowerGroup {M : FiniteGaloisIntermediateField K Ω}
    (h : ∀ x : K₁, algebraMap K₁ Ω x ∈ M.toIntermediateField) (j : ℤ) :
    (finiteLevelLowerGroup K Ω M j).comap (AlgEquiv.restrictScalarsHom K) =
      finiteLevelLowerGroup K₁ Ω (extendFiniteGalois h) j := by
  ext τ
  simp only [finiteLevelLowerGroup, Subgroup.mem_comap, Subgroup.mem_inf]
  exact and_congr (restrictScalars_mem_localWildInertia_iff τ)
    (absoluteFiniteRestriction_restrictScalars_mem_lowerRamificationGroupInt_iff h τ j)

end Langlands.Henniart.Laumon
