import Langlands.Covering.KazhdanPatterson.KPCentralSquareSamples
import Langlands.Covering.KazhdanPatterson.KPMirabolicSquareWhittaker
import Langlands.Representation.Unitary.SquareIntegrableProof

/-! # Whittaker forms by restriction to the mirabolic subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open MeasureTheory HarmonicAnalysis Filter GeneralLinear
open scoped _root_.Topology Matrix

variable {F : Type} [Field F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The projective topology induces the original topology on the mirabolic. -/
theorem mirabolic_separation (N : Set (mirabolic m F)) (hN : N ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (1 : GeneralLinear (m+1) F), ∀ (x : GeneralLinear (m+1) F), x ∈ U →
      ∀ a : mirabolic m F, x⁻¹ * a.val ∈ Subgroup.center (GeneralLinear (m+1) F) → a ∈ N := by
  let j := Fin.last m
  let f := fun x : GeneralLinear (m+1) F => (x.val j j)⁻¹ • x.val
  have hf : ContinuousAt f 1 := by
    have he : Continuous (fun x : GeneralLinear (m+1) F => x.val j j) := (entry j j).continuous
    exact (he.continuousAt.inv₀ (by simp)).smul Units.continuous_val.continuousAt
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa [f] using hf.tendsto
  have he := (RankinSelberg.isEmbedding_generalLinear_val (K := F) (m+1)).isInducing.comp
    (show _root_.Topology.IsInducing (Subtype.val : mirabolic m F → GeneralLinear (m+1) F)
      from .subtypeVal)
  rw [he.nhds_eq_comap] at hN
  obtain ⟨W,hW,hsub⟩ := hN
  refine ⟨f ⁻¹' W, ht hW, fun x hx a ha => hsub ?_⟩
  have hz : a.val⁻¹ * x ∈ Subgroup.center (GeneralLinear (m+1) F) := by
    simpa using (Subgroup.center _).inv_mem ha
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨b,hb⟩ := hz
  have hx' : x.val = (b : F) • a.val.val := by
    have heq : x = Matrix.GeneralLinearGroup.scalar (Fin (m+1)) b * a.val := by
      rw [Matrix.GeneralLinearGroup.scalar_commute b a.val, hb, mul_inv_cancel_left]
    rw [heq, Units.val_mul]
    change Matrix.scalar _ (b : F) * _ = _
    rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  have hj : a.val.val j j = 1 := by simp [a.property j, j]
  have heq : f x = a.val.val := by
    unfold f
    rw [hx', Matrix.smul_apply, hj, smul_eq_mul, mul_one, inv_smul_smul₀ b.ne_zero]
  change a.val.val ∈ W
  rw [← heq]
  exact hx

variable [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

omit [IsTopologicalGroup E] in
/-- Separated samples from the mirabolic remain separated modulo the ambient center. -/
theorem hasSquareBound_restrict (p : G →* GeneralLinear (m+1) F) (hp : Continuous p)
    (hs : Function.Surjective p) (C : Cover F m E) (i : E →* G)
    (hi : ∀ g, p (i g) = (C.proj g).val) (ρ : Representation ℂ G V)
    (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
    (hρ : IsSquareIntegrableModCenter ρ μ) (ℓ : SmoothDual ρ) :
    HasSquareBound C (ρ.comp i) ℓ.val := by
  intro v N hN _
  obtain ⟨U,hU,hu⟩ := mirabolic_separation N hN
  obtain ⟨B,hB,hb⟩ := kpCentralSquareSamples G V ρ μ hρ ℓ v (p ⁻¹' U)
    ((hp.tendsto 1) (by rwa [map_one]))
  refine ⟨B,hB,fun ι _ g _ he => hb ι (fun j => i (g j)) ?_⟩
  intro j k x hx hz
  apply he
  apply hu (p x) hx
  have h := Subgroup.map_center_le_center hs (show p (x⁻¹ * ((i (g j))⁻¹ * i (g k))) ∈
    (Subgroup.center G).map p from ⟨_,hz,rfl⟩)
  simpa only [map_mul,map_inv,hi,Subgroup.coe_mul,Subgroup.coe_inv] using h

/-- A square-integrable irreducible representation of a central extension
admits a Whittaker functional on a compatible lifted mirabolic. -/
def KPSquareWhittakerRestrictionStatement : Prop :=
  ∀ (F : Type) [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F) (m : ℕ)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (p : G →* GeneralLinear (m+1) F) (C : Cover F m E) (i : E →* G)
    (ρ : Representation ℂ G V) (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
    Continuous p → Function.Surjective p → p.ker ≤ Subgroup.center G →
    Continuous i → (∀ g, p (i g) = (C.proj g).val) →
    (∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K) →
    ρ.IsIrreducible → IsSquareIntegrableModCenter ρ μ →
    ∃ Λ : Module.Dual ℂ V, Λ ≠ 0 ∧ IsWhittakerForm C (ρ.comp i) ψ Λ

theorem kpSquareWhittakerRestriction : KPSquareWhittakerRestrictionStatement := by
  intro F _ _ _ _ ψ m G _ _ _ _ _ E _ _ _ V _ _ p C i ρ μ _ hp hs hk hc hi hco hρ hsq
  obtain ⟨ℓ,hn⟩ := exists_nonzero_smoothDual_of_irreducible_compact_cofinal hco ρ hsq.1.1 hρ
  have hb := hasSquareBound_restrict p hp hs C i hi ρ μ hsq ℓ
  have hfix : ∀ᶠ g in 𝓝 (1 : E), ∀ v, ℓ.val ((ρ.comp i) g v) = ℓ.val v := by
    obtain ⟨K,hK⟩ := ℓ.property
    filter_upwards [(hc.tendsto 1) (K.isOpen.mem_nhds (by rw [map_one]; exact K.one_mem))] with g hg v
    have he : ρ.dual (i g)⁻¹ ℓ.val = ℓ.val := hK ⟨_,K.inv_mem hg⟩
    have he' := DFunLike.congr_fun he v
    change ℓ.val (ρ ((i g)⁻¹)⁻¹ v) = _ at he'
    rwa [inv_inv] at he'
  have hu : HasUnitaryKernel C (ρ.comp i) := by
    intro z hz
    obtain ⟨c,-⟩ := hsq.2
    have h : i z ∈ Subgroup.center G := hk (by rw [MonoidHom.mem_ker, hi, hz]; rfl)
    exact ⟨_,c.norm_eq_one ⟨_,h⟩,c.acts ⟨_,h⟩⟩
  obtain ⟨Λ,hΛ,hw,-⟩ := kpMirabolicSquareWhittaker F ψ m E V C _ ℓ.val
    (isSmooth_comp i hc hsq.1.1) hfix hu hb hn
  exact ⟨Λ,hΛ,hw⟩

end Langlands.KazhdanPatterson.MirabolicRank
