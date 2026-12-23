import Langlands.Endoscopy.Cover.FiniteDescent

/-! # Continuity and surjectivity of the finite Weil map

For fields `F ⊆ E ⊆ K` with `E/F` finite and normal, restriction `Aut(K/F) → Gal(E/F)` is
continuous for the Krull topologies, the topology of `Gal(E/F)` being discrete. Hence, for a
continuous `q : W → Aut(K/F)`, the finite Weil map `finiteWeilMap F E K q` is continuous, and it
is onto when `K/F` is normal and `q` has dense range: the fibres of restriction are nonempty open
cosets of the subgroup of `Aut(K/F)` fixing `E`. This proves `FiniteWeilMapStatement`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover

universe u w

section FiniteWeilMap

variable (F E K : Type u) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K]

/-- Restriction `Aut(K/F) → Gal(E/F)` to a finite normal subextension `E` of `K/F` is continuous
for the Krull topologies: the kernel contains the open subgroup fixing the image of `E` in `K`,
and the topology of `Gal(E/F)` is discrete. -/
theorem continuous_restrictNormalHom_of_finiteDimensional [FiniteDimensional F E] [Normal F E] :
    Continuous (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E) := by
  let E' : IntermediateField F K := (IsScalarTower.toAlgHom F E K).fieldRange
  have : FiniteDimensional F E' :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F E K)).toLinearEquiv.finiteDimensional
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, nhds_discrete (E ≃ₐ[F] E), Filter.tendsto_pure]
  filter_upwards [(IntermediateField.fixingSubgroup_isOpen E').mem_nhds
    E'.fixingSubgroup.one_mem] with σ hσ
  refine AlgEquiv.ext fun x => (algebraMap E K).injective ?_
  change algebraMap E K (σ.restrictNormal E x) = algebraMap E K x
  rw [AlgEquiv.restrictNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff E' σ).1 hσ _ ⟨x, rfl⟩

/-- For `q` continuous for the Krull topology, the finite Weil map is continuous. -/
theorem continuous_finiteWeilMap [FiniteDimensional F E] [Normal F E] {W : Type w} [Group W]
    [TopologicalSpace W] {q : W →* (K ≃ₐ[F] K)} (hq : Continuous q) :
    Continuous (finiteWeilMap F E K q) :=
  (continuous_restrictNormalHom_of_finiteDimensional F E K).comp hq

/-- For `K/F` normal and `q` with dense range for the Krull topology, the finite Weil map is onto
`Gal(E/F)`: every `τ ∈ Gal(E/F)` extends to some `σ ∈ Aut(K/F)`, so the fibre of restriction
over `τ` is a nonempty open subset of `Aut(K/F)` and meets the range of `q`. -/
theorem finiteWeilMap_surjective [FiniteDimensional F E] [Normal F E] [Normal F K] {W : Type w}
    [Group W] {q : W →* (K ≃ₐ[F] K)} (hq : DenseRange q) :
    Function.Surjective (finiteWeilMap F E K q) := by
  intro τ
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := K) τ
  obtain ⟨w, hw⟩ := hq.exists_mem_open
    ((isOpen_discrete ({τ} : Set (E ≃ₐ[F] E))).preimage
      (continuous_restrictNormalHom_of_finiteDimensional F E K))
    ⟨σ, hσ⟩
  exact ⟨w, hw⟩

end FiniteWeilMap

/-- `FiniteWeilMapStatement`: the finite Weil map is continuous for a continuous `q`, and onto
when moreover `q` has dense range. -/
theorem finiteWeilMapStatement : FiniteWeilMapStatement.{u, w} := by
  intro F E K _ _ _ _ _ _ _ _ _ _ W _ _ q hq
  exact ⟨continuous_finiteWeilMap F E K hq, fun hd => finiteWeilMap_surjective F E K hd⟩

end Langlands.Endoscopy.Cover
