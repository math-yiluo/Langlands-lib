import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.Distribution.PrincipalDistributionDescent
import Langlands.HarmonicAnalysis.Distribution.SupportedDescentCovarianceProof
import Langlands.HarmonicAnalysis.UnitConjugation.GroupSliceOrbitalVanishing
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensityStatement

/-! # Principal descent of regular orbital vanishing on a group slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set TraceFormula
open _root_.Topology

section Conjugation

variable {E Y : Type*} [Group E]

/-- Conjugation of the values of a map into a group. -/
def groupSliceConjugation (m : Y → E) (z : E × Y) : E :=
  z.1 * m z.2 * z.1⁻¹

theorem groupSliceConjugation_mul (m : Y → E) (k g : E) (x : Y) :
    groupSliceConjugation m (k * g, x) =
      k * groupSliceConjugation m (g, x) * k⁻¹ := by
  simp only [groupSliceConjugation, mul_inv_rev]
  group

end Conjugation

section Stabilizer

variable {E H B : Type*} [Group E] [Group H] [Ring B] [TopologicalSpace B] [IsTopologicalRing B]
  [TopologicalSpace E] [TopologicalSpace H] {U : Set B}
  (m : U → E) (j : H →* E) (p : H →* Bˣ)
  (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U) (x : U)

local notation "C" => groupSliceConjugation m
local notation "T" => conjugationCentralizer x.val
local notation "L" => Subgroup.comap p T
local notation "S" => twistedCentralizer (MonoidHom.id E) (m x)

/-- The principal fiber at a slice point identifies its ambient centralizer with
the inverse image of the unit centralizer in the acting group. -/
def groupSliceCentralizerEquiv (hj : IsEmbedding j)
    (hFib : ∀ a b, C a = C b ↔
      ∃ h : H, b = (a.1 * j h, conjugationHomeomorphOn U hInv (p h)⁻¹ a.2)) :
    L ≃ₜ* S := by
  have hfix (h : H) : conjugationHomeomorphOn U hInv (p h)⁻¹ x = x ↔ h ∈ L := by
    change _ ↔ p h ∈ T
    rw [← (T).inv_mem_iff (x := p h), mem_conjugationCentralizer_iff_smul]
    rw [Subtype.ext_iff, conjugationHomeomorphOn_apply_val, conjugationHomeomorph_eq_smul]
  have hcentral (g : E) : g ∈ S ↔ C (1, x) = C (g, x) := by
    rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
    simp only [groupSliceConjugation, one_mul, inv_one, mul_one]
    constructor
    · intro hg
      rw [hg, mul_inv_cancel_right]
    · intro hg
      simpa only [inv_mul_cancel_right] using (congrArg (· * g) hg).symm
  have hmem (g : E) : g ∈ S ↔ ∃ h : L, j h.val = g := by
    rw [hcentral, hFib]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨⟨h, (hfix h).mp (congrArg Prod.snd hh).symm⟩, ?_⟩
      simpa only [one_mul] using (congrArg Prod.fst hh).symm
    · rintro ⟨h, rfl⟩
      exact ⟨h.val, Prod.ext (one_mul _).symm ((hfix h.val).mpr h.property).symm⟩
  let k := (j.comp (L).subtype).codRestrict S (fun h => (hmem (j h.val)).mpr ⟨h, rfl⟩)
  have hk : IsEmbedding k :=
    (hj.comp IsEmbedding.subtypeVal).codRestrict _ (fun h => (hmem (j h.val)).mpr ⟨h, rfl⟩)
  have hs : Surjective k := by
    intro g
    obtain ⟨h, hh⟩ := (hmem g.val).mp g.property
    exact ⟨h, Subtype.ext hh⟩
  let e := hk.toHomeomorphOfSurjective hs
  exact
    { toMulEquiv := MulEquiv.ofBijective k ⟨hk.injective, hs⟩
      continuous_toFun := hk.continuous
      continuous_invFun := e.symm.continuous }

@[simp] theorem groupSliceCentralizerEquiv_val (hj : IsEmbedding j)
    (hFib : ∀ a b, C a = C b ↔
      ∃ h : H, b = (a.1 * j h, conjugationHomeomorphOn U hInv (p h)⁻¹ a.2))
    (t : L) : (groupSliceCentralizerEquiv m j p hInv x hj hFib t).val = j t.val := rfl

end Stabilizer

section LocalDensity

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {B : Type*} [Ring B] [Algebra F B] [FiniteDimensional F B]
  [TopologicalSpace B] [IsModuleTopology F B] [IsTopologicalRing B]
  [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B] [MeasurableSpace Bˣ]
  [BorelSpace Bˣ]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [LocallyCompactSpace E] [SecondCountableTopology E] [TotallyDisconnectedSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {U : Set B} (m : U → E) (j : H →* E) (p : H →* Bˣ)

local notation "C" => groupSliceConjugation m
local notation "Ω" => range C

/-- Orbital density for the projected subgroup annihilates invariant distributions
on tests supported in the clopen saturation of a principal group slice. -/
theorem distribution_eq_zero_on_groupSlice_of_orbitalVanishing
    (hj : IsClosedEmbedding j) (hp : Continuous p) (hopen : IsOpenMap p)
    (Γ : Subgroup Bˣ) [Γ.Normal] [Γ.FiniteIndex] (hΓ : p.range = Γ)
    (hcomm : commutator Bˣ ≤ Γ) (hU : IsClopen U) (hΩ : IsClopen Ω)
    (hm : Continuous m) (hOpen : IsOpenMap C)
    (hInv : ∀ g : Bˣ, ∀ x ∈ U, conjugationHomeomorph g x ∈ U)
    (hFib : ∀ a b, C a = C b ↔
      ∃ h : H, b = (a.1 * j h, conjugationHomeomorphOn U hInv (p h)⁻¹ a.2))
    (hDensity : SubgroupRegularOrbitalDensityFor F (A := B))
    (μE : Measure E) [μE.IsHaarMeasure] [μE.IsMulRightInvariant] [μE.IsInvInvariant]
    (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hRight : ∀ x : U, x.val ∈ regularSet F B →
      ∀ (μ : Measure ((conjugationCentralizer x.val).comap p)) [μ.IsHaarMeasure],
        μ.IsMulRightInvariant)
    (f : SchwartzBruhat E) (hf : support (f : E → ℂ) ⊆ Ω)
    (hVan : ∀ x : U, x.val ∈ regularSet F B →
      let S := twistedCentralizer (MonoidHom.id E) (m x)
      letI : MeasurableSpace (LeftQuotient S) := borel _
      letI : BorelSpace (LeftQuotient S) := ⟨rfl⟩
      ∀ (μS : Measure S) [μS.IsHaarMeasure] [μS.IsMulRightInvariant]
        (ν : Measure (LeftQuotient S)), IsCompatible S μE μS ν →
          orbitalIntegral (m x) ν f = 0)
    (D : Distribution E) (hD : Distribution.IsConjugationInvariant D) : D f = 0 := by
  let : LocallyCompactSpace U := hU.2.locallyCompactSpace
  let π (z : E × U) : Ω := ⟨C z, mem_range_self z⟩
  have hπ : Continuous π :=
    ((continuous_fst.mul (hm.comp continuous_snd)).mul continuous_fst.inv).subtype_mk _
  have hπo : IsOpenMap π := by
    intro V hV
    have he : π '' V = (Subtype.val : Ω → E) ⁻¹' (C '' V) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, he⟩
        exact ⟨w, hw, Subtype.ext he⟩
    rw [he]
    exact (hOpen _ hV).preimage continuous_subtype_val
  have hπs : Surjective π := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  let β (h : H) := conjugationHomeomorphOn U hInv (p h)
  have hβ : Continuous (fun z : H × U => β z.1 z.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun z : H × U => (p z.1 : B) * z.2.val * ((p z.1)⁻¹ : Bˣ).val)
    exact ((Units.continuous_val.comp (hp.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      (Units.continuous_coe_inv.comp (hp.comp continuous_fst))
  have hOne (x : U) : β 1 x = x :=
    Subtype.ext (by change conjugationHomeomorph (p 1) x.val = _; rw [map_one, conjugationHomeomorph_one])
  have hMul (a b : H) (x : U) : β (a * b) x = β a (β b x) := by
    apply Subtype.ext
    change conjugationHomeomorph (p (a * b)) x.val = _
    rw [map_mul, conjugationHomeomorph_mul]
    rfl
  obtain ⟨P, hSurj, hP⟩ := SchwartzBruhat.exists_principalProductAveraging j hj β hβ hOne hMul
    π hπ hπo hπs (by simpa only [π, Subtype.mk.injEq, β, map_inv] using hFib) μH
  have hinv (k : E) {y : E} (hy : y ∈ Ω) : Distribution.conjugationHomeomorph k y ∈ Ω := by
    obtain ⟨⟨g, x⟩, rfl⟩ := hy
    exact ⟨(k * g, x), groupSliceConjugation_mul m k g x⟩
  let α (k : E) : Ω ≃ₜ Ω :=
    (Distribution.conjugationHomeomorph k).subtype (fun y =>
      ⟨hinv k, fun hy => by
        simpa [mul_assoc] using hinv k⁻¹ hy⟩)
  let D₀ := Distribution.restrictOpen hΩ.2 D
  have hD₀ (k : E) : Distribution.pushforward (α k) D₀ = D₀ := by
    ext a
    rw [Distribution.pushforward_apply]
    change D (SchwartzBruhat.extendZero hΩ.2 (Hecke.TestFunction.pullback (α k) a)) =
      D (SchwartzBruhat.extendZero hΩ.2 a)
    rw [SchwartzBruhat.extendZero_pullback hΩ.2 (Distribution.conjugationHomeomorph k) (α k)
      (fun _ => rfl)]
    exact (Distribution.isConjugationInvariant_iff D).mp hD k _
  obtain ⟨R, hR, hEval⟩ := Distribution.exists_principalDescendedDistribution j α β hMul π hπs
    (fun k g x => Subtype.ext (groupSliceConjugation_mul m k g x))
    μE μH P hP D₀ hD₀
  let R₀ := Distribution.clopenCutoff hU Subset.rfl R
  have hR₀ : IsSubgroupConjugationInvariant Γ R₀ := by
    intro u hu
    obtain ⟨h, rfl⟩ := show u ∈ p.range from hΓ.symm ▸ hu
    change Distribution.pushforward (conjugationHomeomorph (p h))
      (Distribution.clopenCutoff hU Subset.rfl R) = R₀
    have hmem (x : B) : x ∈ U ↔ conjugationHomeomorph (p h) x ∈ U := by
      refine ⟨hInv (p h) x, fun hx => ?_⟩
      have hh := hInv (p h)⁻¹ _ hx
      rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at hh
    rw [(Distribution.clopenCutoff_spec hU Subset.rfl R).2.2
      (conjugationHomeomorph (p h)) (β h) (fun _ => rfl) hmem, hR]
  obtain ⟨a, ha⟩ := hSurj (SchwartzBruhat.restrictClosed hΩ.1 f)
  have hfP : SchwartzBruhat.extendZero hΩ.2 (P a) = f := by
    ext y
    by_cases hy : y ∈ Ω
    · rw [SchwartzBruhat.extendZero_apply_of_mem hΩ.2 _ hy, ha, SchwartzBruhat.restrictClosed_apply]
    · rw [SchwartzBruhat.extendZero_apply_of_not_mem hΩ.2 _ hy]
      exact (notMem_support.mp fun h => hy (hf h)).symm
  let b := Distribution.partialApplyFst (Distribution.ofMeasure μE) a
  have hVanB : RegularSubgroupOrbitalVanishing F Γ (SchwartzBruhat.extendZero hU.2 b) := by
    intro x hx _ _ μD _ μT _ _ νD hνD hconv
    by_cases hxU : x ∈ U
    · let y : U := ⟨x, hxU⟩
      let S := twistedCentralizer (MonoidHom.id E) (m y)
      let T := conjugationCentralizer x
      let L := T.comap p
      have hT : IsClosed (T : Set Bˣ) := by
        change IsClosed {g : Bˣ | g ∈ conjugationCentralizer x}
        simp only [mem_conjugationCentralizer_iff]
        exact isClosed_eq (Units.continuous_val.mul continuous_const)
          (continuous_const.mul Units.continuous_val)
      have hL : IsClosed (L : Set H) := hT.preimage hp
      have hS : IsClosed (S : Set E) :=
        isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
      let : LocallyCompactSpace L := hL.locallyCompactSpace
      let : LocallyCompactSpace S := hS.locallyCompactSpace
      let : SecondCountableTopology L := IsEmbedding.subtypeVal.secondCountableTopology
      let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
      let : MeasurableSpace (LeftQuotient L) := borel _
      let : BorelSpace (LeftQuotient L) := ⟨rfl⟩
      let : MeasurableSpace (LeftQuotient S) := borel _
      let : BorelSpace (LeftQuotient S) := ⟨rfl⟩
      let μL : Measure L := haar
      let : μL.IsMulRightInvariant := hRight y hx μL
      let : μL.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μL
      let e := groupSliceCentralizerEquiv m j p hInv y hj.isEmbedding hFib
      let μS : Measure S := μL.map e
      let : μS.IsHaarMeasure := e.isHaarMeasure_map μL
      let : μS.IsMulRightInvariant := isMulRightInvariant_map e μL
      let : μS.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μS
      let : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
      let : μE.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μE
      obtain ⟨νH, hνH⟩ := compatibleMeasureExists L hL μH μL
      obtain ⟨νE, hνE⟩ := compatibleMeasureExists S hS μE μS
      have hMeasure : μS.map Subtype.val = μL.map (fun t : L => j t.val) :=
        Measure.map_map continuous_subtype_val.measurable e.continuous.measurable
      refine subgroupOrbitalDistribution_eq_zero_of_groupSliceAveraging p y (m y) j
        hj.continuous hp hopen Γ hΓ hU hInv μE μH μD μS μL μT νE νH νD hνE hνH hνD
        hMeasure hconv a f (fun g => ?_) (hVan y hx μS νE hνE)
      have he : g⁻¹ * m y * g = C (g⁻¹, y) := by simp [groupSliceConjugation]
      rw [he, ← hfP, SchwartzBruhat.extendZero_apply_of_mem hΩ.2 _ (mem_range_self (g⁻¹, y))]
      change P a (π (g⁻¹, y)) = _
      simp only [hP, β, map_inv]
    · rw [subgroupOrbitalDistribution_apply]
      have hZero : orbitalIntegrand x (SchwartzBruhat.extendZero hU.2 b) = 0 := by
        funext q
        induction q using Quotient.inductionOn with
        | _ g =>
          rw [orbitalIntegrand_mk]
          apply SchwartzBruhat.extendZero_apply_of_not_mem
          intro hg
          have he : conjugationHomeomorph g (conjugationHomeomorph g⁻¹ x) = x := by
            rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one]
          exact hxU (he ▸ hInv g _ (by simpa using hg))
      simp only [hZero, Pi.zero_apply, integral_zero]
  have hΓopen : IsOpen (Γ : Set Bˣ) := by
    rw [← hΓ]
    change IsOpen (range p)
    rw [← image_univ]
    exact hopen _ isOpen_univ
  have hZero := hDensity Γ hΓopen inferInstance hcomm _ hVanB R₀ hR₀
  rw [← hfP]
  change D₀ (P a) = 0
  rw [hEval]
  exact ((Distribution.clopenCutoff_spec hU Subset.rfl R).2.1 hU.2 b
    (fun y _ => y.property)).symm.trans hZero

end LocalDensity

end Langlands.HarmonicAnalysis.UnitConjugation
