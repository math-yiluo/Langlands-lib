import Langlands.Shimura.PEL.HarrisNormOneTemperedGeometry
import Langlands.Shimura.PEL.HarrisNormOneTemperedPair
import Langlands.Shimura.Unitary.HarrisUnitaryMaximalCompact
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Representation.Archimedean.IndexTwoAdmissibility

/-! # A maximal compact subgroup of the full norm-one Harris group -/

noncomputable section

open NumberField Algebra
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

section Multiplier

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The multiplier-one subgroup of the norm-one group. -/
abbrev normOneMultiplierKernel : Subgroup (normOne σ) :=
  ((multiplier σ).comp (normOne σ).subtype).ker

end Multiplier

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G₁" => normOne σ
local notation "P" => normOneMultiplierKernel σ
local notation "K₁" => normOneCompactStabilizer D C
local notation "U" => HarrisUnitaryGroup n I d
local notation "τ" => harrisArchimedeanInvolution n I d
local notation "e" => realGroupChartHomeomorph D C

private def normOneUnitaryChartHom : P →* U := by
  let chart := (τ).underlyingUnit.comp
    ((e).toMonoidHom.comp ((normOne σ).subtype.comp (Subgroup.subtype P)))
  exact chart.codRestrict (harrisArchimedeanInvolution n I d).unitary fun g => by
    have hg : (τ).multiplier (e g.val.val) = 1 :=
      (C.realSimilitudesEquiv_multiplier D.totallyRealBasis g.val.val).trans g.property
    have hsim := (τ).mem_similitudes_iff (e g.val.val).val |>.mp (e g.val.val).property
    change (e g.val.val).val.2 = 1 at hg
    rw [hg, Units.val_one, map_one] at hsim
    exact ((τ).mem_unitary_iff _).mpr hsim

private theorem unitaryInclusion_normOneUnitaryChartHom (g : P) :
    (τ).unitaryInclusion (normOneUnitaryChartHom D C g) = e g.val.val := by
  have hg : (τ).multiplier (e g.val.val) = 1 :=
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis g.val.val).trans g.property
  exact Subtype.ext (Prod.ext rfl hg.symm)

/-- On the multiplier-one component the real chart takes values in the
product of the unitary groups at the real places. -/
def normOneUnitaryChart : P ≃ₜ* U := by
  let f := normOneUnitaryChartHom D C
  have hf : Function.Bijective f := by
    refine ⟨fun g h heq => ?_, fun k => ?_⟩
    · apply Subtype.ext
      apply Subtype.ext
      apply (e).injective
      rw [← unitaryInclusion_normOneUnitaryChartHom D C g,
        ← unitaryInclusion_normOneUnitaryChartHom D C h]
      exact congrArg (τ).unitaryInclusion heq
    · let g := (e).symm ((τ).unitaryInclusion k)
      have hchart : e g = (τ).unitaryInclusion k := (e).apply_symm_apply _
      have hν := (C.realSimilitudesEquiv_multiplier D.totallyRealBasis g)
      change (τ).multiplier (e g) = multiplier σ g at hν
      rw [hchart] at hν
      change 1 = multiplier σ g at hν
      let g₁ : G₁ := ⟨g, by change multiplier σ g ^ 2 = 1; rw [← hν, one_pow]⟩
      refine ⟨⟨g₁, hν.symm⟩, ?_⟩
      exact Subtype.ext (congrArg (fun x : HarrisRealGroup n I d => x.val.1) hchart)
  let m := MulEquiv.ofBijective f hf
  refine ⟨m, ?_, ?_⟩
  · exact ((continuous_fst.comp continuous_subtype_val).comp
      ((e).continuous.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
  · have hinv (k : U) : (m.symm k).val.val = (e).symm ((τ).unitaryInclusion k) := by
      apply (e).injective
      rw [(e).apply_symm_apply, ← unitaryInclusion_normOneUnitaryChartHom D C]
      exact congrArg (τ).unitaryInclusion (m.apply_symm_apply k)
    exact (((e).symm.continuous.comp continuous_unitaryInclusion).congr
      (fun k => (hinv k).symm)).subtype_mk _ |>.subtype_mk _

/-- The compact factor of the Harris stabilizer has multiplier one. -/
theorem normOneCompactStabilizer_le_multiplierKernel : K₁ ≤ P := by
  intro g hg
  let k : D.archimedeanCentralizer C := normOneCompactInclusion D C ⟨g, hg⟩
  have hpos := harrisKInfinity_multiplier_pos n I d
    (Nat.zero_lt_of_lt C.rank_gt_one) (D.archimedeanCentralizerChartEquiv C k)
  have hν := C.realSimilitudesEquiv_multiplier D.totallyRealBasis g.val
  change 0 < ((τ).multiplier (C.realSimilitudesEquiv D.totallyRealBasis g.val) : ℝ) at hpos
  rw [hν] at hpos
  change 0 < (multiplier σ g.val : ℝ) at hpos
  refine (multiplier_eq_one_or_neg_one_normOne D g).resolve_right fun h => ?_
  rw [h] at hpos
  exact (by norm_num : ¬ (0 : ℝ) < (-1 : ℝ)) hpos

private theorem normOneCompactStabilizer_comap_eq :
    (K₁).comap (Subgroup.subtype P) =
      (harrisUnitaryCompact n I d).comap (normOneUnitaryChart D C).toMonoidHom := by
  ext g
  change g.val.val ∈ D.archimedeanCentralizer C ↔
    (τ).unitaryInclusion (normOneUnitaryChartHom D C g) ∈ harrisKInfinity n I d
  rw [unitaryInclusion_normOneUnitaryChartHom]
  exact (D.realSimilitudesEquiv_mem_harrisKInfinity C g.val.val).symm

/-- The compact factor of the Harris stabilizer is maximal compact in the
multiplier-one subgroup. -/
theorem normOneCompactStabilizer_isMaximalCompact_multiplierKernel :
    Langlands.CompactIwasawa.IsMaximalCompact ((K₁).comap (Subgroup.subtype P)) := by
  rw [normOneCompactStabilizer_comap_eq]
  exact (Langlands.CompactIwasawa.isMaximalCompact_comap_equiv
    (normOneUnitaryChart D C)).mpr harrisUnitaryCompact_isMaximalCompact

private theorem isCompact_normOneCompactStabilizer : IsCompact (K₁ : Set G₁) := by
  have h := (normOneCompactStabilizer_isMaximalCompact_multiplierKernel D C).1.image
    (continuous_subtype_val : Continuous ((↑) : P → G₁))
  convert h using 1
  ext g
  constructor
  · intro hg
    exact ⟨⟨g, normOneCompactStabilizer_le_multiplierKernel D C hg⟩, hg, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

omit [IsScalarTower E F A] in
private theorem isClosed_normOneMultiplierKernel : IsClosed (P : Set G₁) := by
  have : Module.Finite ℚ A := D.finite_rat
  exact isClosed_eq ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp
    continuous_subtype_val) continuous_const

/-- The subgroup of multiplier one in every compact overgroup of the
compact stabilizer is the compact stabilizer itself. -/
theorem normOneCompactStabilizer_eq_inf_multiplierKernel (L : Subgroup G₁)
    (hL : IsCompact (L : Set G₁)) (hle : K₁ ≤ L) : L ⊓ P = K₁ := by
  have hc : IsCompact (L.comap (Subgroup.subtype P) : Set P) :=
    (isClosed_normOneMultiplierKernel D).isClosedEmbedding_subtypeVal.isCompact_preimage hL
  have heq := (normOneCompactStabilizer_isMaximalCompact_multiplierKernel D C).2
    (L.comap (Subgroup.subtype P)) hc (Subgroup.comap_mono hle)
  refine le_antisymm ?_ (le_inf hle (normOneCompactStabilizer_le_multiplierKernel D C))
  rintro g ⟨hg, hν⟩
  have hg' : (⟨g, hν⟩ : P) ∈ L.comap (Subgroup.subtype P) := hg
  rw [heq] at hg'
  exact hg'

private theorem mem_stabilizer_or_coset (L : Subgroup G₁) (hL : IsCompact (L : Set G₁))
    (hle : K₁ ≤ L) {a g : G₁} (ha : a ∈ L) (haν : multiplier σ a.val = -1)
    (hg : g ∈ L) : g ∈ K₁ ∨ ∃ k : K₁, g = a * k.val := by
  have hker := normOneCompactStabilizer_eq_inf_multiplierKernel D C L hL hle
  rcases multiplier_eq_one_or_neg_one_normOne D g with hν | hν
  · exact Or.inl (hker ▸ (show g ∈ L ⊓ P from ⟨hg, hν⟩))
  · have hak : a⁻¹ * g ∈ L ⊓ P := ⟨L.mul_mem (L.inv_mem ha) hg, by
      change multiplier σ (a.val⁻¹ * g.val) = 1
      rw [map_mul, map_inv, hν, ← haν, inv_mul_cancel]⟩
    exact Or.inr ⟨⟨a⁻¹ * g, hker ▸ hak⟩, by simp⟩

/-- There is a maximal compact subgroup of the full norm-one group containing
the compact factor of the Harris stabilizer. -/
theorem exists_normOneMaximalCompact :
    ∃ L : Subgroup G₁, Langlands.CompactIwasawa.IsMaximalCompact L ∧ K₁ ≤ L := by
  by_cases h : ∃ L : Subgroup G₁, IsCompact (L : Set G₁) ∧ K₁ ≤ L ∧
      ∃ g ∈ L, multiplier σ g.val = -1
  · obtain ⟨L, hL, hle, a, haL, ha⟩ := h
    refine ⟨L, ⟨hL, fun M hM hLM => le_antisymm ?_ hLM⟩, hle⟩
    intro g hg
    rcases mem_stabilizer_or_coset D C M hM (hle.trans hLM) (hLM haL) ha hg with
      hg | ⟨k, rfl⟩
    · exact hle hg
    · exact L.mul_mem haL (hle k.property)
  · refine ⟨K₁, ⟨isCompact_normOneCompactStabilizer D C, fun L hL hle =>
      le_antisymm ?_ hle⟩, le_rfl⟩
    have hker := normOneCompactStabilizer_eq_inf_multiplierKernel D C L hL hle
    intro g hg
    have hν := (multiplier_eq_one_or_neg_one_normOne D g).resolve_right
      (fun hν => h ⟨L, hL, hle, g, hg, hν⟩)
    exact hker ▸ (show g ∈ L ⊓ P from ⟨hg, hν⟩)

/-- Passing to a compact overgroup of the Harris stabilizer preserves its
finite vectors. -/
theorem finitePart_eq_of_normOneCompactStabilizer_le
    {V : Type h} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ
      (normOne D.rationalInvolution) V)
    (L : Subgroup G₁) (hL : IsCompact (L : Set G₁)) (hle : K₁ ≤ L) :
    (FiniteVectors.subrepresentation (ρ.comp L.subtype)).toSubmodule =
      (FiniteVectors.subrepresentation (ρ.comp (Subgroup.subtype K₁))).toSubmodule := by
  ext x
  change FiniteVectors.IsFiniteVector (ρ.comp L.subtype) x ↔
    FiniteVectors.IsFiniteVector (ρ.comp (Subgroup.subtype K₁)) x
  let S := FiniteVectors.orbitSpan (ρ.comp (Subgroup.subtype K₁)) x
  constructor
  · intro hx
    let : Module.Finite ℂ (FiniteVectors.orbitSpan (ρ.comp L.subtype) x) := hx
    change Module.Finite ℂ S
    apply Submodule.finiteDimensional_of_le
      (S₂ := FiniteVectors.orbitSpan (ρ.comp L.subtype) x)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact FiniteVectors.action_mem_orbitSpan (ρ.comp L.subtype) ⟨k.val, hle k.property⟩ x
  · intro hx
    let : Module.Finite ℂ S := hx
    change Module.Finite ℂ (FiniteVectors.orbitSpan (ρ.comp L.subtype) x)
    by_cases h : ∃ a ∈ L, multiplier σ a.val = -1
    · obtain ⟨a, ha, haν⟩ := h
      apply Submodule.finiteDimensional_of_le (S₂ := S ⊔ S.map (ρ a))
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      rcases mem_stabilizer_or_coset D C L hL hle ha haν g.property with hg | ⟨k, hk⟩
      · exact (show S ≤ S ⊔ S.map (ρ a) from le_sup_left)
          (FiniteVectors.action_mem_orbitSpan (ρ.comp (Subgroup.subtype K₁)) ⟨g.val, hg⟩ x)
      · apply (show S.map (ρ a) ≤ S ⊔ S.map (ρ a) from le_sup_right)
        refine Submodule.mem_map.mpr ⟨ρ k.val x,
          FiniteVectors.action_mem_orbitSpan (ρ.comp (Subgroup.subtype K₁)) k x, ?_⟩
        change ρ a (ρ k.val x) = ρ g.val x
        rw [hk, map_mul, Module.End.mul_apply]
    · have heq : L = K₁ := by
        refine le_antisymm (fun g hg => ?_) hle
        have hν := (multiplier_eq_one_or_neg_one_normOne D g).resolve_right
          (fun hν => h ⟨g, hg, hν⟩)
        exact (normOneCompactStabilizer_eq_inf_multiplierKernel D C L hL hle) ▸
          (show g ∈ L ⊓ P from ⟨hg, hν⟩)
      rw [heq]
      exact hx

/-- Admissibility on the compact factor of the Harris stabilizer is
equivalent to admissibility on any compact overgroup. -/
theorem isAdmissible_iff_of_normOneCompactStabilizer_le
    {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (π : normOne D.rationalInvolution →* (V →L[ℂ] V))
    (L : Subgroup G₁) (hL : IsCompact (L : Set G₁)) (hle : K₁ ≤ L) :
    Archimedean.IsAdmissible π L ↔ Archimedean.IsAdmissible π K₁ := by
  have : Module.Finite ℚ A := D.finite_rat
  have hker := normOneCompactStabilizer_eq_inf_multiplierKernel D C L hL hle
  have hmem (g : L) : g.val ∈ K₁ ↔ multiplier σ g.val.val = 1 :=
    ⟨fun h => normOneCompactStabilizer_le_multiplierKernel D C h,
      fun h => hker ▸ (show g.val ∈ L ⊓ P from ⟨g.property, h⟩)⟩
  have hneg (g : L) (hg : g.val ∉ K₁) : multiplier σ g.val.val = -1 :=
    (multiplier_eq_one_or_neg_one_normOne D g.val).resolve_left (hg ∘ (hmem g).mpr)
  by_cases h : ∃ a : L, multiplier σ a.val.val = -1
  · obtain ⟨a, ha⟩ := h
    have hsign : (1 : ℝˣ) ≠ -1 := by
      intro heq
      have heq' : (1 : ℝ) = -1 := congrArg Units.val heq
      norm_num at heq'
    have ha' : a.val ∉ K₁ := fun hg => hsign (((hmem a).mp hg).symm.trans ha)
    have hopen : IsOpen {g : L | g.val ∈ K₁} := by
      have hm : Continuous fun g : L => multiplier σ g.val.val :=
        (AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp
          (continuous_subtype_val.comp continuous_subtype_val)
      convert (isClosed_eq hm (continuous_const (y := (-1 : ℝˣ)))).isOpen_compl using 1
      ext g
      exact ⟨fun hg hm => hsign (((hmem g).mp hg).symm.trans hm),
        fun hg => (hmem g).mpr ((multiplier_eq_one_or_neg_one_normOne D g.val).resolve_right hg)⟩
    refine ⟨fun hπ => hπ.of_open_indexTwo hle hopen a ha' ?_,
      fun hπ => hπ.of_subgroup_le hle⟩
    intro g hg
    have hν := hneg g hg
    apply (hmem (g * a⁻¹)).mpr
    change multiplier σ (g.val.val * a.val.val⁻¹) = 1
    rw [map_mul, map_inv, hν, ← ha, mul_inv_cancel]
  · have heq : L = K₁ := le_antisymm
        (fun g hg => (hmem ⟨g, hg⟩).mpr ((multiplier_eq_one_or_neg_one_normOne D g).resolve_right
          (fun hν => h ⟨⟨g, hg⟩, hν⟩))) hle
    rw [heq]

end Langlands.Shimura.KottwitzReal
