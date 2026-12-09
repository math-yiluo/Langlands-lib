import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

namespace RealReductiveGroup

/-- The Lie algebra centre lies in every Cartan subalgebra. -/
theorem center_le_cartan (h : R.IsCartanSubalgebra 𝔱) {X : R.lieAlgebra}
    (hX : X ∈ LieAlgebra.center ℝ R.lieAlgebra) : X ∈ 𝔱 := by
  rw [← h.self_normalizing]
  apply (𝔱.mem_normalizer_iff X).mpr
  intro Y _
  have hz := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra X).mp hX Y
  rw [← lie_skew X Y, hz, neg_zero]
  exact 𝔱.zero_mem

/-- If the centre lies in the centralizer of a compact Cartan, it is compact. -/
theorem isCompact_center_of_le_compactCartan (h : R.IsCompactCartan 𝔱)
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱) :
    IsCompact (Subgroup.center G : Set G) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let : T2Space G := R.isEmbedding.t2Space
  have hClosed : IsClosed (Subgroup.center G : Set G) := by
    have he : (Subgroup.center G : Set G) = Set.centralizer (Set.univ : Set G) := by
      ext g
      simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_centralizer_iff,
        Set.mem_univ, true_implies, eq_comm]
    rw [he]
    exact Set.isClosed_centralizer _
  refine R.isCompact_maximalCompact.of_isClosed_subset hClosed ?_
  intro g hg
  let X : R.lieAlgebra := ⟨R.logGram g, R.logGram_mem_lieAlgebra g⟩
  have hX : X ∈ 𝔱 := by
    rw [← h.1.self_normalizing]
    apply (𝔱.mem_normalizer_iff X).mpr
    intro Y hY
    have hc := (R.adjoint_eq_self_iff_commute g Y).mp ((hZ hg).2 Y hY)
    have hd := congrArg R.dagger hc.eq
    rw [R.dagger.apply_mul, R.dagger.apply_mul, R.mem_realKAlgebra.mp (h.2 hY),
      neg_mul, mul_neg, neg_inj] at hd
    have hcomm : Commute (Y : 𝔸) (R.dagger (R.toUnits g : 𝔸)) := hd
    have hz := (ParabolicPair.commute_logGram (g := g) (hcomm.mul_right hc.symm)).symm
    have hXY : ⁅X, Y⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hz.eq)
    rw [hXY]
    exact 𝔱.zero_mem
  have hneg : R.logGram g = -R.logGram g :=
    (R.dagger_logGram g).symm.trans (R.mem_realKAlgebra.mp (h.2 hX))
  have hz : R.logGram g = 0 := by
    have htwo : (2 : ℝ) • R.logGram g = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact hneg
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact (R.mem_maximalCompact_iff_dagger_mul_self g).mpr (by
    simpa [hz] using (R.exp_logGram g).symm)

end RealReductiveGroup

namespace CompactCentreDerivedProduct

/-- The projection kills the central summand of the target Lie algebra. -/
theorem lieProjection_eq_zero_of_mem_center (P : CompactCentreDerivedProduct R)
    {X : R.lieAlgebra} (hX : X ∈ LieAlgebra.center ℝ R.lieAlgebra) : P.lieProjection X = 0 := by
  let : LieAlgebra.HasTrivialRadical ℝ P.derivedGroup.lieAlgebra := P.derived_semisimple
  have h := (LieModule.mem_maxTrivSubmodule ℝ P.derivedGroup.lieAlgebra
    P.derivedGroup.lieAlgebra (P.lieProjection X)).mpr ?_
  · have hrad := LieAlgebra.center_le_radical ℝ P.derivedGroup.lieAlgebra h
    rwa [LieAlgebra.HasTrivialRadical.radical_eq_bot, LieSubmodule.mem_bot] at hrad
  · intro Y
    rw [← P.projection_inclusion Y, ← LieHom.map_lie]
    rw [LieModule.mem_maxTrivSubmodule] at hX
    rw [hX, map_zero]

end CompactCentreDerivedProduct

namespace CompactCentreDerivedProduct.CartanData

variable {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

/-- The Cartan projection is a retraction of the Lie algebra inclusion. -/
theorem projection_leftInverse : Function.LeftInverse C.projection C.inclusion := by
  intro X
  apply Subtype.ext
  rw [C.projection_apply, C.inclusion_apply, P.projection_inclusion]

/-- The difference between a Cartan element and its derived part is central. -/
theorem sub_inclusion_projection_mem_center (X : 𝔱) :
    ((X - C.inclusion (C.projection X) : 𝔱) : R.lieAlgebra) ∈
      LieAlgebra.center ℝ R.lieAlgebra := by
  change (X : R.lieAlgebra) - ((C.inclusion (C.projection X) : 𝔱) : R.lieAlgebra) ∈
    LieAlgebra.center ℝ R.lieAlgebra
  rw [C.inclusion_apply, C.projection_apply]
  exact P.central_remainder X

theorem projection_eq_zero_of_mem_center (X : 𝔱)
    (hX : (X : R.lieAlgebra) ∈ LieAlgebra.center ℝ R.lieAlgebra) : C.projection X = 0 := by
  apply Subtype.ext
  rw [C.projection_apply, P.lieProjection_eq_zero_of_mem_center hX]
  rfl

/-- The form on the central Cartan summand extended by zero on the derived summand. -/
def centralCartanForm (lam : 𝔱 →ₗ[ℝ] ℂ) : 𝔱 →ₗ[ℝ] ℂ :=
  lam - (lam.comp C.inclusion).comp C.projection

theorem centralCartanForm_apply (lam : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    C.centralCartanForm lam X = lam (X - C.inclusion (C.projection X)) := by
  simp [centralCartanForm]

/-- The inclusion of the derived compact Cartan is continuous for the subgroup topologies. -/
theorem continuous_cartanGroupInclusion : Continuous C.cartanGroupInclusion := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def, C.cartanGroupInclusion_apply]
  exact continuous_subtype_val.comp continuous_subtype_val

/-- The positive roots of the restricted parameter pull back to precisely the target roots. -/
theorem positiveRootsOfForm_eq_image (lam : 𝔱 →ₗ[ℝ] ℂ) :
    R.positiveRootsOfForm 𝔱 lam = (·.comp C.projection) ''
      P.derivedGroup.positiveRootsOfForm C.cartan (lam.comp C.inclusion) := by
  ext β
  constructor
  · intro hβ
    obtain ⟨α, rfl⟩ := C.roots_image β hβ.1
    have hα := (C.root_iff α).mp hβ.1
    refine ⟨α, ⟨hα, ?_⟩, rfl⟩
    rw [← C.root_pairing lam α hα]
    exact hβ.2
  · rintro ⟨α, hα, rfl⟩
    refine ⟨(C.root_iff α).mpr hα.1, ?_⟩
    rw [C.root_pairing lam α hα.1]
    exact hα.2

/-- The compact positive roots are preserved by the same pullback. -/
theorem compactPositiveRootsOfForm_eq_image (lam : 𝔱 →ₗ[ℝ] ℂ) :
    {α ∈ R.positiveRootsOfForm 𝔱 lam | R.IsCompactRoot 𝔱 α} = (·.comp C.projection) ''
      {α ∈ P.derivedGroup.positiveRootsOfForm C.cartan (lam.comp C.inclusion) |
        P.derivedGroup.IsCompactRoot C.cartan α} := by
  ext β
  constructor
  · rintro ⟨hβ, hβc⟩
    rw [C.positiveRootsOfForm_eq_image lam] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    exact ⟨α, ⟨hα, (C.compact_root_iff α).mp hβc⟩, rfl⟩
  · rintro ⟨α, ⟨hα, hαc⟩, rfl⟩
    refine ⟨?_, (C.compact_root_iff α).mpr hαc⟩
    rw [C.positiveRootsOfForm_eq_image lam]
    exact ⟨α, hα, rfl⟩

/-- Differentials of compact Cartan characters restrict by the Lie algebra inclusion. -/
theorem isCharacterDifferential_comp
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (h : R.IsCharacterDifferential 𝔱 ξ ν) :
    P.derivedGroup.IsCharacterDifferential C.cartan (ξ.comp C.cartanGroupInclusion)
      (ν.comp C.inclusion) := by
  intro X b hb
  change ((ξ (C.cartanGroupInclusion b) : ℂˣ) : ℂ) = Complex.exp (ν (C.inclusion X))
  apply h
  rw [C.cartanGroupInclusion_apply, hb, P.exp_inclusion, C.inclusion_apply]

/-- Restricting the regular parameter preserves regularity. -/
theorem isRegularParameter_comp (lam : 𝔱 →ₗ[ℝ] ℂ) (h : R.IsRegularParameter 𝔱 lam) :
    P.derivedGroup.IsRegularParameter C.cartan (lam.comp C.inclusion) := by
  intro α hα
  rw [← C.root_pairing lam α hα]
  exact h (α.comp C.projection) ((C.root_iff α).mpr hα)

/-- The regular Cartan element exhibiting a chamber projects to the derived Cartan. -/
theorem positiveRootsOf_eq_image (X : 𝔱) : R.positiveRootsOf 𝔱 X = (·.comp C.projection) ''
    P.derivedGroup.positiveRootsOf C.cartan (C.projection X) := by
  ext β
  constructor
  · intro hβ
    obtain ⟨α, rfl⟩ := C.roots_image β hβ.1
    exact ⟨α, ⟨(C.root_iff α).mp hβ.1, hβ.2⟩, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨(C.root_iff α).mpr hα.1, hα.2⟩

/-- The shifted character lattice on the target restricts to the derived Cartan. -/
theorem isHarishChandraParameter_comp (lam : 𝔱 →ₗ[ℝ] ℂ) (h : R.IsHarishChandraParameter 𝔱 lam) :
    P.derivedGroup.IsHarishChandraParameter C.cartan (lam.comp C.inclusion) := by
  obtain ⟨Δ, ⟨X, hX, rfl⟩, hDom, ξ, hξ, hν⟩ := h
  let ΔD := P.derivedGroup.positiveRootsOf C.cartan (C.projection X)
  have hImage : R.positiveRootsOf 𝔱 X = (·.comp C.projection) '' ΔD := C.positiveRootsOf_eq_image X
  refine ⟨ΔD, ⟨C.projection X, ?_, rfl⟩, ?_, ξ.comp C.cartanGroupInclusion, ?_, ?_⟩
  · intro α hα
    exact hX (α.comp C.projection) ((C.root_iff α).mpr hα)
  · intro α hα
    have hRoot : P.derivedGroup.IsRoot C.cartan α := hα.1
    rw [← C.root_pairing lam α hRoot]
    exact hDom _ (hImage.symm ▸ Set.mem_image_of_mem _ hα)
  · exact hξ.comp C.continuous_cartanGroupInclusion
  · have hComp := C.isCharacterDifferential_comp hν
    rw [hImage, rho_image_comp_of_surjective _ C.projection_leftInverse.surjective] at hComp
    convert hComp using 1
    ext Y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, C.projection_leftInverse Y]

end CompactCentreDerivedProduct.CartanData

end Langlands.RealReductive
