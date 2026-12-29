import Langlands.Endoscopy.Classification.BinaryCompactTest
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Correspondence.AssemblyTwist

/-! # Small shells and transport of compact levels to the split torus -/

noncomputable section
namespace Langlands.Endoscopy.Classification.BinaryGL
open MeasureTheory Filter _root_.Topology Correspondence Hecke
open scoped Langlands.PadicField.CanonicalLocalField Classical
universe u

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]
local notation "ν" => ValuativeRel.valuation E

/-- The maximal compact of the multiplicative group. -/
def unitLevel (E : Type u) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : OpenSubgroup Eˣ where
  carrier := {x | ValuativeRel.valuation E x.val = 1}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at *
    rw [hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, map_inv₀] at *
    rw [hx, inv_one]
  isOpen' := clopen_sphere.isOpen.preimage Units.continuous_val

theorem unitLevel_compact : IsCompact (unitLevel E : Set Eˣ) := by
  apply Units.isEmbedding_val₀.isInducing.isCompact_preimage'
    (K := {x : E | ν x = 1})
  · exact (LocalFieldData.ofInstances E).isCompact_integers.of_isClosed_subset
      (clopen_sphere (E := E)).isClosed (fun x hx => le_of_eq hx)
  · intro x hx
    have hn : x ≠ 0 := by
      intro h
      exact zero_ne_one ((map_zero (ν)).symm.trans (h ▸ (show ν x = 1 from hx)))
    exact ⟨Units.mk0 x hn, rfl⟩

def shell (U : OpenSubgroup Eˣ) (t : Eˣ) : Set Eˣ := {x | t⁻¹ * x ∈ U}

theorem shell_open (U : OpenSubgroup Eˣ) (t : Eˣ) : IsOpen (shell U t) :=
  U.isOpen.preimage (continuous_const.mul continuous_id)

theorem level_compact {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) :
    IsCompact (U : Set Eˣ) := unitLevel_compact.of_isClosed_subset U.isClosed hu

theorem shell_compact {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) (t : Eˣ) :
    IsCompact (shell U t) := by
  exact (Homeomorph.mulLeft t⁻¹).isCompact_preimage.mpr (level_compact hu)

theorem eventually_small {U : OpenSubgroup Eˣ} (hu : U ≤ unitLevel E) :
    ∀ᶠ t : Eˣ in comap Units.val (𝓝 (0 : E)), SmallShell (shell U t) t := by
  have := LocalFieldTopology.t2Space E
  have ho : IsOpen (Units.val '' (U : Set Eˣ)) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ U.isOpen
  obtain ⟨γ,hγ⟩ := ((ν).mem_nhds_iff (x := 1)).1 (ho.mem_nhds ⟨1, U.one_mem, rfl⟩)
  have ha : ∀ᶠ y : E in 𝓝 0, (ν).restrict y < γ.val :=
    ((ν).hasBasis_nhds_zero.mem_of_mem (i := γ) trivial)
  have hb : ∀ᶠ y : E in 𝓝 0, ν y < 1 := by
    have hl : ∀ᶠ y : E in 𝓝 0, (ν).restrict y < 1 :=
      (ν).hasBasis_nhds_zero.mem_of_mem (i := 1) trivial
    exact hl.mono fun _ h => (ν).restrict_lt_one_iff.mp h
  filter_upwards [(tendsto_comap (f := (Units.val : Eˣ → E))).eventually ha, (tendsto_comap (f := (Units.val : Eˣ → E))).eventually hb] with t ht ht'
  refine ⟨ht', ?_, ?_⟩
  · intro x hx
    have hv : ν (t⁻¹ * x).val = 1 := hu hx
    rw [← mul_inv_cancel_left t x, Units.val_mul, map_mul, hv, mul_one]
  · intro u hv y
    have hm : u ∈ U := by
      obtain ⟨u',hu',he⟩ := hγ (show (ν).restrict (u.val - 1) < γ.val from
        ((ν).restrict_le_iff.mpr hv).trans_lt ht)
      exact (Units.ext he : u' = u) ▸ hu'
    change t⁻¹ * (y * u) ∈ U ↔ t⁻¹ * y ∈ U
    rw [← mul_assoc]
    exact ⟨fun h => by simpa only [mul_inv_cancel_right, OpenSubgroup.mem_toSubgroup] using U.mul_mem h (U.inv_mem hm),
      fun h => U.mul_mem h hm⟩

/-- Number of cosets of the level inside the maximal compact. -/
def levelIndex (U : OpenSubgroup Eˣ) := U.toSubgroup.relIndex (unitLevel E).toSubgroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {H : LocalGroup.{u}}

def Chart.embed (D : Chart F H) : F.Carrierˣ →* H.X :=
  H.identity.toSubgroup.subtype.comp (D.units F).toMonoidHom

theorem Chart.openEmbed (D : Chart F H) : IsOpenEmbedding (D.embed F) :=
  H.identity.isOpen.isOpenEmbedding_subtypeVal.comp (D.units F).toHomeomorph.isOpenEmbedding

def Chart.level (D : Chart F H) (U : OpenSubgroup F.Carrierˣ) : OpenSubgroup H.X :=
  ⟨U.toSubgroup.map (D.embed F), (D.openEmbed F).isOpenMap _ U.isOpen⟩

theorem Chart.level_le (D : Chart F H) (U : OpenSubgroup F.Carrierˣ) : D.level F U ≤ H.identity := by
  rintro _ ⟨x, _, rfl⟩
  exact (D.units F x).property

theorem Chart.level_compact (D : Chart F H) {U : OpenSubgroup F.Carrierˣ}
    (hu : U ≤ unitLevel F.Carrier) : IsCompact (D.level F U : Set H.X) :=
  (BinaryGL.level_compact hu).image (D.openEmbed F).continuous

theorem Chart.volume_eq (D : Chart F H) {U : OpenSubgroup F.Carrierˣ}
    (hu : U ≤ unitLevel F.Carrier) :
    (D.volume F).toReal = (levelIndex U : ℝ) * H.haar.real (D.level F U : Set H.X) := by
  have hv := Haar.relIndex_mul_measure H.haar (D.level F (unitLevel F.Carrier)).toSubgroup
    (D.level F U).toSubgroup (D.level_compact F le_rfl) (D.level F _).isOpen
    (D.level F U).isOpen (Subgroup.map_mono (show U.toSubgroup ≤ _ from hu))
  change (↑((U.toSubgroup.map (D.embed F)).relIndex
      ((unitLevel F.Carrier).toSubgroup.map (D.embed F))) : ENNReal) *
    H.haar (D.level F U : Set H.X) = D.volume F at hv
  rw [Subgroup.relIndex_map_map_of_injective _ _ (D.openEmbed F).injective] at hv
  rw [← hv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

theorem Chart.volume_ne (D : Chart F H) : ((D.volume F).toReal : ℂ) ≠ 0 :=
  HeckeAlgebra.compactOpen_complex_mass_ne_zero H.haar (D.level F (unitLevel F.Carrier))
    (D.level_compact F le_rfl)

theorem Chart.exists_level (D : Chart F H) (J : OpenSubgroup H.X) (χ : QuasiCharacter F) :
    ∃ U : OpenSubgroup F.Carrierˣ, U ≤ unitLevel F.Carrier ∧ D.level F U ≤ J ∧
      ∀ x ∈ U, χ x = 1 := by
  let V : OpenSubgroup F.Carrierˣ := ⟨χ.toMonoidHom.ker, AssemblyTwist.isOpen_ker_quasiCharacter F χ⟩
  refine ⟨unitLevel F.Carrier ⊓ J.comap (D.embed F) (D.openEmbed F).continuous ⊓ V,
    le_trans inf_le_left inf_le_left, ?_, fun _ hx => hx.2⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hx.1.2

theorem abs_eq_of_val {x y : E} (he : ν x = ν y) :
    (LocalFieldData.ofInstances E).normalizedAbs x =
      (LocalFieldData.ofInstances E).normalizedAbs y := by
  have hd : (LocalFieldData.ofInstances E).discreteValuation x =
      (LocalFieldData.ofInstances E).discreteValuation y :=
    congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt E) he
  have h0 : x = 0 ↔ y = 0 := by rw [← (ν).zero_iff (x := x), ← (ν).zero_iff (x := y), he]
  simp only [LocalFieldData.normalizedAbs, LocalFieldData.ord, hd, h0]

theorem factor_small {s : Eˣ} (hs : ν s.val < 1) :
    factor s = Real.sqrt ((LocalFieldData.ofInstances E).normalizedAbs (s⁻¹).val) := by
  unfold factor
  apply congrArg Real.sqrt
  apply abs_eq_of_val
  have he : (1 - s.val) * (1 - (s⁻¹).val) = - (1 - s.val)^2 * (s⁻¹).val := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hv : ν (1 - s.val) = 1 := by
    rw [(ν).map_sub_eq_of_lt_left (x := 1) (y := s.val) (by rwa [map_one]), map_one]
  rw [he, map_mul, (ν).map_neg, map_pow, hv, one_pow, one_mul]

theorem factor_pos {s : Eˣ} (hs : ν s.val < 1) : 0 < factor s := by
  rw [factor_small hs]
  exact Real.sqrt_pos_of_pos ((LocalFieldData.ofInstances E).normalizedAbs_pos (s⁻¹).ne_zero)

theorem SmallShell.factor_eq {P : Set Eˣ} {t : Eˣ} (h : SmallShell P t) {s : Eˣ}
    (hs : s ∈ P ∨ s⁻¹ ∈ P) : factor s = factor t := by
  have he (x : Eˣ) (hx : x ∈ P) : factor x = factor t := by
    rw [factor_small (h.lt x hx), factor_small h.small]
    apply congrArg Real.sqrt
    apply abs_eq_of_val
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, h.eq_val x hx]
  rcases hs with hs | hs
  · exact he s hs
  · simpa [factor, mul_comm] using he _ hs

theorem Chart.mem_level (D : Chart F H) (U : OpenSubgroup F.Carrierˣ) (t : F.Carrierˣ) :
    (D.units F t).val ∈ D.level F U ↔ t ∈ U := by
  change D.embed F t ∈ U.toSubgroup.map (D.embed F) ↔ _
  exact ⟨fun ⟨x, hx, he⟩ => (D.openEmbed F).injective he ▸ hx, fun ht => ⟨t, ht, rfl⟩⟩

theorem Chart.torus_value (D : Chart F H) {U : OpenSubgroup F.Carrierˣ}
    (hu : U ≤ unitLevel F.Carrier) (s t : F.Carrierˣ) :
    (H.torusTest (D.level F U) (D.level_compact F hu) (D.level_le F U) (D.units F t)).val
        (D.units F s).val =
      if s ∈ shell U t then (H.haar.real (D.level F U : Set H.X) : ℂ)⁻¹ else 0 := by
  change HeckeAlgebra.normalizedIndicator H.haar (D.level F U) (D.level_compact F hu)
    ((D.units F t).val⁻¹ * (D.units F s).val) = _
  rw [HeckeAlgebra.normalizedIndicator_apply]
  have hm : (D.units F t).val⁻¹ * (D.units F s).val ∈ (D.level F U : Set H.X) ↔
      s ∈ shell U t := by
    simpa only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, SetLike.mem_coe, shell, Set.mem_ofPred_eq] using
      D.mem_level F U (t⁻¹ * s)
  simp [Set.indicator_apply, hm, mul_ite]

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] in
theorem shell_inv (U : OpenSubgroup Eˣ) (s t : Eˣ) : s ∈ shell U t⁻¹ ↔ s⁻¹ ∈ shell U t := by
  change (t⁻¹)⁻¹ * s ∈ U ↔ t⁻¹ * s⁻¹ ∈ U
  rw [← OpenSubgroup.mem_toSubgroup (U := U), ← U.inv_mem_iff, mul_inv_rev, inv_inv, mul_comm, OpenSubgroup.mem_toSubgroup]

theorem Chart.average_value (D : Chart F H) {U : OpenSubgroup F.Carrierˣ}
    (hu : U ≤ unitLevel F.Carrier) {t : F.Carrierˣ} (h : SmallShell (shell U t) t) (s : F.Carrierˣ) :
    let b := H.torusAverage (D.level F U) (D.level_compact F hu) (D.level_le F U) (D.units F t)
    (2 : ℂ)⁻¹ * (b.val (D.units F s).val + b.val (D.units F s⁻¹).val) =
      if s ∈ shell U t ∨ s⁻¹ ∈ shell U t then
        (2 : ℂ)⁻¹ * (H.haar.real (D.level F U : Set H.X) : ℂ)⁻¹ else 0 := by
  let l := H.torusTest (D.level F U) (D.level_compact F hu) (D.level_le F U)
  change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((l (D.units F t)).val (D.units F s).val +
    (l (D.units F t)⁻¹).val (D.units F s).val) + (2 : ℂ)⁻¹ *
    ((l (D.units F t)).val (D.units F s⁻¹).val + (l (D.units F t)⁻¹).val (D.units F s⁻¹).val)) = _
  rw [← map_inv]
  simp only [l, D.torus_value F hu, shell_inv, inv_inv]
  by_cases hs : s ∈ shell U t
  · simp [hs, small_disjoint h.lt hs]
    ring
  · by_cases hi : s⁻¹ ∈ shell U t <;> simp [hs, hi]
    ring

open GeneralLinear HarmonicAnalysis TraceFormula BaseChange.TwistedVanDijk
attribute [local instance] glMeas glBorel quotientMeas quotientBorel

def compactVolume (μ : Measure (GeneralLinear 2 F.Carrier)) : ℂ :=
  (μ.real (integralGL F.Carrier 2 : Set (GeneralLinear 2 F.Carrier)) : ℂ)

theorem compactVolume_ne (μ : Measure (GeneralLinear 2 F.Carrier)) [μ.IsHaarMeasure] :
    compactVolume F μ ≠ 0 :=
  HeckeAlgebra.compactOpen_complex_mass_ne_zero μ
    ⟨integralGL F.Carrier 2, isOpen_integralGL 2⟩ (isCompact_integralGL 2)

/-- The level index converts equal centralizer and connected compact volumes into the
mass of the chosen smaller subgroup. The two comes from the reflection average. -/
def transferScalar (μ : Measure (GeneralLinear 2 F.Carrier)) (U : OpenSubgroup F.Carrierˣ)
    (t : F.Carrierˣ) : ℂ :=
  (levelIndex U : ℂ) / (2 * (factor t : ℂ) * compactVolume F μ)

theorem regular_of_values {D : Chart F H} {μ : Measure (GeneralLinear 2 F.Carrier)}
    [μ.IsHaarMeasure] (Q : Orbits F D μ) {U : OpenSubgroup F.Carrierˣ} (hu : U ≤ unitLevel F.Carrier)
    {t : F.Carrierˣ} (h : SmallShell (shell U t) t) (f : SchwartzBruhat (GeneralLinear 2 F.Carrier))
    (hf : TriangularValues (shell U t) (transferScalar F μ U t) f) (hi : CompactInvariant f) :
    Regular F Q f (H.torusAverage (D.level F U) (D.level_compact F hu) (D.level_le F U)
      (D.units F t)) := by
  intro s hs
  rw [D.average_value F hu h s]
  apply mul_left_cancel₀ (D.volume_ne F)
  rw [mul_left_comm, orbit_integral F Q h.lt hf hi]
  by_cases hm : s ∈ shell U t ∨ s⁻¹ ∈ shell U t
  · rw [ite_eq_left hm, ite_eq_left hm, h.factor_eq hm, D.volume_eq F hu, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    have hne := HeckeAlgebra.compactOpen_complex_mass_ne_zero H.haar (D.level F U) (D.level_compact F hu)
    have hc := compactVolume_ne F μ
    have ht : (factor t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factor_pos h.small).ne'
    change (factor t : ℂ) * (compactVolume F μ * transferScalar F μ U t) = _
    unfold transferScalar
    field_simp
  · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero, mul_zero]

end Langlands.Endoscopy.Classification.BinaryGL
