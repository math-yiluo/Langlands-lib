import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open private compactHighestWeightSpace from
  Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeStatement

universe u v u' v' w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {𝔹 : Type u'} [Ring 𝔹] [Algebra ℝ 𝔹] [FiniteDimensional ℝ 𝔹]
  [TopologicalSpace 𝔹] [IsModuleTopology ℝ 𝔹]
  {H : Type v'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {R : RealReductiveGroup 𝔸 G} {D : RealReductiveGroup 𝔹 H}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ D.lieAlgebra}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {dσ : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}
  {Δₖ : Set (𝔰 →ₗ[ℝ] ℂ)}

private theorem mem_compactHighestWeightSpace
    (R : RealReductiveGroup 𝔸 G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (Δₖ : Set (𝔱 →ₗ[ℝ] ℂ)) (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ν : 𝔱 →ₗ[ℝ] ℂ) (v : V) :
    v ∈ compactHighestWeightSpace R 𝔱 Δₖ dπ ν ↔
      (∀ X : 𝔱, dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) v = ν X • v) ∧
      ∀ α ∈ Δₖ, ∀ Y ∈ R.rootSpace 𝔱 α, dπ Y v = 0 := by
  simp only [compactHighestWeightSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall]

section Transport

variable (e : W ≃ₗ[ℂ] V) (f : D.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
  (p : 𝔱 →ₗ[ℝ] 𝔰) (η : 𝔱 →ₗ[ℝ] ℂ)
  (hCartan : ∀ (X : 𝔱) (w : W),
    dπ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (e w) =
      e (dσ ((1 : ℂ) ⊗ₜ[ℝ] (p X : D.lieAlgebra)) w) + η X • e w)
  (hIntertwines : ∀ (Y : D.complexLieAlgebra) (w : W), dπ (f Y) (e w) = e (dσ Y w))
  (hRoots : ∀ α ∈ Δₖ, (D.rootSpace 𝔰 α).map f = R.rootSpace 𝔱 (α.comp p))

include hCartan hIntertwines hRoots in
private theorem mem_compactHighestWeightSpace_transport (ν : 𝔱 →ₗ[ℝ] ℂ) (w : W) :
    e w ∈ compactHighestWeightSpace R 𝔱 ((·.comp p) '' Δₖ) dπ ν ↔
      (∀ X : 𝔱, dσ ((1 : ℂ) ⊗ₜ[ℝ] (p X : D.lieAlgebra)) w = (ν X - η X) • w) ∧
      ∀ α ∈ Δₖ, ∀ Y ∈ D.rootSpace 𝔰 α, dσ Y w = 0 := by
  rw [mem_compactHighestWeightSpace]
  constructor
  · rintro ⟨hWeight, hAnnihilated⟩
    refine ⟨?_, ?_⟩
    · intro X
      apply e.injective
      rw [map_smul, sub_smul]
      exact (eq_sub_iff_add_eq.mpr ((hCartan X w).symm.trans (hWeight X)))
    · intro α hα Y hY
      have hMapped : f Y ∈ R.rootSpace 𝔱 (α.comp p) := by
        rw [← hRoots α hα]
        exact Submodule.mem_map_of_mem hY
      apply e.injective
      rw [map_zero, ← hIntertwines]
      exact hAnnihilated (α.comp p) ⟨α, hα, rfl⟩ (f Y) hMapped
  · rintro ⟨hWeight, hAnnihilated⟩
    refine ⟨?_, ?_⟩
    · intro X
      rw [hCartan, hWeight, map_smul, sub_smul, sub_add_cancel]
    · rintro β ⟨α, hα, rfl⟩ Y hY
      rw [← hRoots α hα] at hY
      obtain ⟨Z, hZ, rfl⟩ := Submodule.mem_map.mp hY
      rw [hIntertwines, hAnnihilated α hα Z hZ, map_zero]

include hCartan hIntertwines hRoots in
private theorem compactHighestWeightSpace_map (hp : Function.Surjective p) (weight : 𝔰 →ₗ[ℝ] ℂ) :
    (compactHighestWeightSpace D 𝔰 Δₖ dσ weight).map e.toLinearMap =
      compactHighestWeightSpace R 𝔱 ((·.comp p) '' Δₖ) dπ (weight.comp p + η) := by
  ext v
  obtain ⟨w, rfl⟩ := e.surjective v
  have hMap : e w ∈ (compactHighestWeightSpace D 𝔰 Δₖ dσ weight).map e.toLinearMap ↔
      w ∈ compactHighestWeightSpace D 𝔰 Δₖ dσ weight := by
    constructor
    · rintro ⟨z, hz, heq⟩
      exact e.injective heq ▸ hz
    · intro hw
      exact Submodule.mem_map_of_mem hw
  rw [hMap, mem_compactHighestWeightSpace,
    mem_compactHighestWeightSpace_transport e f p η hCartan hIntertwines hRoots]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, add_sub_cancel_right]
  exact and_congr_left' hp.forall

/-- The equivalence of highest-weight spaces from an action intertwiner, a split Cartan
projection, and the corresponding scalar shift and compact root-space images. -/
def compactHighestWeightSpaceEquiv (hp : Function.Surjective p) (weight : 𝔰 →ₗ[ℝ] ℂ) :
    compactHighestWeightSpace D 𝔰 Δₖ dσ weight ≃ₗ[ℂ]
      compactHighestWeightSpace R 𝔱 ((·.comp p) '' Δₖ) dπ (weight.comp p + η) :=
  e.ofSubmodules _ _ (compactHighestWeightSpace_map e f p η hCartan hIntertwines hRoots hp weight)

include hCartan hIntertwines hRoots in
/-- Transport a multiplicity-one space and the positive-root sum bound when the Cartan
action on the complementary summand is scalar. -/
theorem compactHighestWeights_transport
    (i : 𝔰 →ₗ[ℝ] 𝔱) (hi : Function.RightInverse i p)
    (Δ : Set (𝔰 →ₗ[ℝ] ℂ)) (low : 𝔰 →ₗ[ℝ] ℂ)
    (hLow : Module.finrank ℂ (compactHighestWeightSpace D 𝔰 Δₖ dσ low) = 1)
    (hBound : ∀ weight : 𝔰 →ₗ[ℝ] ℂ, compactHighestWeightSpace D 𝔰 Δₖ dσ weight ≠ ⊥ →
      ∃ roots : List (𝔰 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧ weight = low + roots.sum) :
    Module.finrank ℂ
        (compactHighestWeightSpace R 𝔱 ((·.comp p) '' Δₖ) dπ (low.comp p + η)) = 1 ∧
    ∀ ν : 𝔱 →ₗ[ℝ] ℂ, compactHighestWeightSpace R 𝔱 ((·.comp p) '' Δₖ) dπ ν ≠ ⊥ →
      ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ (·.comp p) '' Δ) ∧
        ν = (low.comp p + η) + roots.sum := by
  refine ⟨?_, ?_⟩
  · rw [← (compactHighestWeightSpaceEquiv e f p η hCartan hIntertwines hRoots hi.surjective
      low).finrank_eq, hLow]
  · intro ν hν
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
    obtain ⟨w, rfl⟩ := e.surjective v
    have hw₀ : w ≠ 0 := by
      intro hw
      simp [hw] at hv₀
    obtain ⟨hWeight, hAnnihilated⟩ :=
      (mem_compactHighestWeightSpace_transport e f p η hCartan hIntertwines hRoots ν w).mp hv
    let weight := (ν - η).comp i
    have hw : w ∈ compactHighestWeightSpace D 𝔰 Δₖ dσ weight := by
      rw [mem_compactHighestWeightSpace]
      refine ⟨?_, hAnnihilated⟩
      intro X
      simpa only [weight, LinearMap.comp_apply, LinearMap.sub_apply, hi X] using hWeight (i X)
    have hWeightExtension : ν = weight.comp p + η := by
      ext X
      change ν X = (ν (i (p X)) - η (i (p X))) + η X
      apply eq_add_of_sub_eq
      apply smul_left_injective ℂ hw₀
      change (ν X - η X) • w = (ν (i (p X)) - η (i (p X))) • w
      rw [← hWeight X, ← hWeight (i (p X)), hi (p X)]
    have hNonzero : compactHighestWeightSpace D 𝔰 Δₖ dσ weight ≠ ⊥ := by
      intro hBot
      exact hw₀ ((Submodule.mem_bot ℂ).mp (hBot ▸ hw))
    obtain ⟨roots, hMem, hSum⟩ := hBound weight hNonzero
    let F := LinearMap.lcomp ℂ ℂ p
    refine ⟨roots.map F, ?_, ?_⟩
    · intro α hα
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact ⟨β, hMem β hβ, rfl⟩
    · rw [hWeightExtension]
      change F weight + η = F low + η + (roots.map F).sum
      rw [← map_list_sum, hSum, map_add]
      abel

end Transport

/-- The half sum commutes with pulling back a root set along a surjective Cartan projection. -/
theorem rho_image_comp_of_surjective {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (p : A →ₗ[ℝ] B) (hp : Function.Surjective p)
    (Δ : Set (B →ₗ[ℝ] ℂ)) :
    RealReductiveGroup.rho ((·.comp p) '' Δ) = (RealReductiveGroup.rho Δ).comp p := by
  classical
  let F := LinearMap.lcomp ℂ ℂ p
  have hF : Function.Injective F := LinearMap.lcomp_injective_of_surjective p hp
  change (2⁻¹ : ℂ) • (∑ᶠ α ∈ F '' Δ, α) = F ((2⁻¹ : ℂ) • ∑ᶠ α ∈ Δ, α)
  rw [map_smul, finsum_mem_image hF.injOn]
  congr 1
  simp only [finsum_mem_def]
  change (∑ᶠ α, Δ.indicator F α) = F (∑ᶠ α, Δ.indicator id α)
  have hSum := F.toAddMonoidHom.map_finsum_of_injective hF (Δ.indicator id)
  change F (∑ᶠ α, Δ.indicator id α) = ∑ᶠ α, F (Δ.indicator id α) at hSum
  rw [hSum]
  congr 1
  funext α
  by_cases h : α ∈ Δ <;> simp [h]

end Langlands.RealReductive
