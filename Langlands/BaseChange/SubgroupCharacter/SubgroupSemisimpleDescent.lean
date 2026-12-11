import Langlands.BaseChange.TwistedCharacter.SemisimpleDescentDistribution
import Langlands.BaseChange.TwistedCharacter.SemisimpleClopenDomain
import Langlands.BaseChange.TwistedCharacter.EmbeddedTestPushforward
import Langlands.HarmonicAnalysis.Distribution.OpenChartPushforward
import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff

/-!
# Semisimple descent for an open subgroup of the units

Let `R` be a finite-dimensional normed algebra over a proper nontrivially normed field `F`,
`K` an open subgroup of `Rˣ`, `s ∈ K`, and `α` the automorphism of `R` given by conjugation by
`s`. The fixed algebra `S` of `α` is the centralizer of `s`. The conjugation map
`(g, y) ↦ g s (1 + y) g⁻¹` from `K` times the points `y` of the descent domain with
`1 + y ∈ K` back to `K` has a test pushforward (`SubgroupDescentPushforwardStatement`, proved by
`exists_subgroupDescentPushforward` when `R` is complete with ultrametric norm, second
countable, locally compact and totally disconnected, the Haar measure on `Rˣ` is right
invariant and `Units.val` is an open embedding). For a distribution `D` on `K` invariant under
conjugation by `K`, the pullback of `D` along such a pushforward is Haar measure tensored with a
distribution on the slice, invariant under conjugation by the units of `S` lying in `K`
(`SubgroupSemisimpleDescentDistributionStatement`, which assumes `R` complete; proved by
`subgroupSemisimpleDescentDistribution` when `K` is Hausdorff, locally compact, totally
disconnected and second countable, `S` is second countable, the measure on `K` is a
bi-invariant Haar measure and the restricted measure on the slice is s-finite). Cutting off to
a clopen neighborhood of zero gives a distribution on `S` (`SubgroupSemisimpleDescentStatement`,
which assumes the norm of `F` ultrametric and `R` complete; proved by `subgroupSemisimpleDescent`
under the hypotheses of `exists_subgroupDescentPushforward` and an additive Haar measure on
`S`). All of these hold for `F` a nonarchimedean local field and `R = M_n(F)`. This is the
descent near a semisimple element of Harish-Chandra 1999, §18 (printed pp. 76–77), with the
conjugating group replaced by `K`.
See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis Set Function _root_.Topology
open Hecke.TestFunction (pullback)

section Slice

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R] (α : R ≃ₐ[F] R)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α

/-- The unit `1 + y` of `R` at a point `y` of the descent domain. -/
def adjointSliceUnit (y : U) : Rˣ :=
  Units.map (adjointFixedAlgebra α).val.toMonoidHom y.property.1.unit

omit [CompleteSpace R] in
@[simp]
theorem adjointSliceUnit_val (y : U) : (adjointSliceUnit α y : R) = 1 + y.val.val := by
  change ((adjointFixedAlgebra α).val (↑(y.property.1.unit : Sˣ))) = _
  rw [IsUnit.unit_spec]
  rfl

theorem continuous_adjointSliceUnit : Continuous (adjointSliceUnit α) := by
  apply (Units.isOpenEmbedding_val (R := R)).isEmbedding.continuous_iff.mpr
  have h : (Units.val ∘ adjointSliceUnit α) = fun y : U => 1 + y.val.val :=
    funext (adjointSliceUnit_val α)
  rw [h]
  exact continuous_const.add (continuous_subtype_val.comp continuous_subtype_val)

omit [CompleteSpace R] in
/-- The unit `1 + y` of a fixed point is fixed by `α`. -/
theorem adjointSliceUnit_fixed (y : U) :
    Units.map α.toMonoidHom (adjointSliceUnit α y) = adjointSliceUnit α y := by
  apply Units.ext
  change α (adjointSliceUnit α y : R) = adjointSliceUnit α y
  rw [adjointSliceUnit_val, map_add, map_one]
  exact congrArg (1 + ·) y.val.property

variable (K : Subgroup Rˣ)

/-- The points `y` of the descent domain whose unit `1 + y` lies in `K`. -/
def subgroupConjugationDomain : Set S :=
  {y | ∃ hy : y ∈ U, adjointSliceUnit α ⟨y, hy⟩ ∈ K}

local notation "UK" => subgroupConjugationDomain α K

omit [CompleteSpace R] in
theorem subgroupConjugationDomain_subset : UK ⊆ U := fun _ hy => hy.fst

theorem isOpen_subgroupConjugationDomain (hK : IsOpen (K : Set Rˣ)) : IsOpen UK := by
  have h : UK = Subtype.val '' (adjointSliceUnit α ⁻¹' (K : Set Rˣ)) := by
    ext y
    constructor
    · rintro ⟨hy, hyK⟩
      exact ⟨⟨y, hy⟩, hyK, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
  rw [h]
  exact (isOpen_adjointConjugationDomain α).isOpenMap_subtype_val _
    (hK.preimage (continuous_adjointSliceUnit α))

/-- The inclusion of the subgroup domain into the descent domain. -/
def subgroupDomainInclusion : UK → U := Set.inclusion (subgroupConjugationDomain_subset α K)

theorem isOpenEmbedding_subgroupDomainInclusion (hK : IsOpen (K : Set Rˣ)) :
    IsOpenEmbedding (subgroupDomainInclusion α K) := by
  apply (IsOpenEmbedding.of_comp_iff _
    (isOpen_adjointConjugationDomain α).isOpenEmbedding_subtypeVal).mp
  exact (isOpen_subgroupConjugationDomain α K hK).isOpenEmbedding_subtypeVal

/-- The unit `1 + y` as an element of `K`. -/
def subgroupSliceUnit (y : UK) : K :=
  ⟨adjointSliceUnit α ⟨y.val, y.property.fst⟩, y.property.snd⟩

theorem continuous_subgroupSliceUnit : Continuous (subgroupSliceUnit α K) :=
  ((continuous_adjointSliceUnit α).comp
    (continuous_inclusion (subgroupConjugationDomain_subset α K))).subtype_mk _

variable (s : K)

/-- The conjugation map `(g, y) ↦ g s (1 + y) g⁻¹` of the descent to the subgroup `K`. -/
def subgroupSliceConjugation (z : K × UK) : K :=
  z.1 * (s * subgroupSliceUnit α K z.2) * z.1⁻¹

theorem continuous_subgroupSliceConjugation [IsTopologicalGroup Rˣ] :
    Continuous (subgroupSliceConjugation α K s) := by
  have h₁ : Continuous fun z : K × UK => z.1 := continuous_fst
  have h₂ : Continuous fun z : K × UK => subgroupSliceUnit α K z.2 :=
    (continuous_subgroupSliceUnit α K).comp continuous_snd
  exact (h₁.mul (continuous_const.mul h₂)).mul h₁.inv

omit [CompleteSpace R] in
/-- With `α` conjugation by `s`, the subgroup conjugation map is the ambient descent map
followed by right translation by `s`. -/
theorem subgroupSliceConjugation_val
    (hα : ∀ g : Rˣ, Units.map α.toMonoidHom g = (s : Rˣ) * g * (s : Rˣ)⁻¹) (z : K × UK) :
    ((subgroupSliceConjugation α K s z : K) : Rˣ) =
      adjointConjugationOnUnits α (z.1, subgroupDomainInclusion α K z.2) * (s : Rˣ) := by
  let u := adjointSliceUnit α (subgroupDomainInclusion α K z.2)
  have hu : (s : Rˣ) * u = u * s := by
    have h := hα u
    rw [adjointSliceUnit_fixed] at h
    calc (s : Rˣ) * u = (s * u * (s : Rˣ)⁻¹) * s := by group
      _ = u * s := by rw [← h]
  have hval : ((subgroupSliceUnit α K z.2 : K) : Rˣ) = u := rfl
  change (z.1 : Rˣ) * ((s : Rˣ) * (subgroupSliceUnit α K z.2 : Rˣ)) * (z.1 : Rˣ)⁻¹ =
    (z.1 : Rˣ) * u * (Units.map α.toMonoidHom (z.1 : Rˣ))⁻¹ * s
  rw [hval, hα, hu]
  group

end Slice

section Pushforward

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A test pushforward composed with a measure-preserving homeomorphism of the target. -/
theorem isTestPushforward_comp_homeomorph {μ : Measure X} {ν : Measure Y}
    {p : X → Y} {P : SchwartzBruhat X →ₗ[ℂ] SchwartzBruhat Y}
    (hP : SchwartzBruhat.IsTestPushforward μ ν p P) (b : Y ≃ₜ Y) (hb : MeasurePreserving b ν ν) :
    SchwartzBruhat.IsTestPushforward μ ν (b ∘ p)
      ((Hecke.TestFunction.pullback b.symm).toLinearMap.comp P) := by
  intro f g
  let g' := Hecke.TestFunction.pullback b g
  have h := hP f g'
  calc
    _ = ∫ y, P f (b.symm y) * g y ∂ν := rfl
    _ = ∫ y, P f y * g (b y) ∂ν := by
      rw [← hb.integral_comp b.measurableEmbedding]
      simp only [Homeomorph.symm_apply_apply]
    _ = ∫ x, f x * g (b (p x)) ∂μ := h
    _ = _ := rfl

end Pushforward

section Descent

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R] (α : R ≃ₐ[F] R)
  [IsUltrametricDist R] [SecondCountableTopology R] [LocallyCompactSpace R]
  [TotallyDisconnectedSpace R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [MeasurableSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)]
  (K : Subgroup Rˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K

private theorem comap_prodMap_eq {X₁ X₂ Y₁ Y₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] {f : X₁ → Y₁} {g : X₂ → Y₂}
    (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g) (μ : Measure Y₁) (ν : Measure Y₂)
    [SFinite μ] [SFinite ν] [SFinite (ν.comap g)] :
    (μ.prod ν).comap (Prod.map f g) = (μ.comap f).prod (ν.comap g) := by
  let h := hf.prodMap hg
  apply h.map_injective
  rw [h.map_comap, ← map_prod_map _ _ hf.measurable hg.measurable,
    hf.map_comap, hg.map_comap, range_prodMap, prod_restrict]

/-- The descent map to an open subgroup has a test pushforward for the restricted Haar
measures. -/
def SubgroupDescentPushforwardStatement (ν : Measure S) [ν.IsAddHaarMeasure] (μ : Measure Rˣ)
    [μ.IsHaarMeasure] : Prop :=
  have := ‹BorelSpace R›;
  have := ‹BorelSpace Rˣ›;
  have := ‹BorelSpace (adjointFixedAlgebra α)›;
  IsOpen (K : Set Rˣ) →
  (∀ g : Rˣ, Units.map α.toMonoidHom g = (s : Rˣ) * g * (s : Rˣ)⁻¹) →
  ∃ P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K,
    SchwartzBruhat.IsTestPushforward
      ((μ.comap ((↑) : K → Rˣ)).prod (ν.comap ((↑) : UK → S))) (μ.comap ((↑) : K → Rˣ))
      (subgroupSliceConjugation α K s) P

theorem exists_subgroupDescentPushforward (ν : Measure S) [ν.IsAddHaarMeasure]
    (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (hval : IsOpenEmbedding (Units.val : Rˣ → R)) :
    SubgroupDescentPushforwardStatement α K s ν μ := by
  intro hK hα
  have hU := isOpen_adjointConjugationDomain α
  have hUK := isOpen_subgroupConjugationDomain α K hK
  let _ : ProperSpace S := FiniteDimensional.proper F S
  let _ : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology Rˣ := hval.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace Rˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let ξ := ν.comap (Subtype.val : U → S)
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  let _ : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ν
    continuous_subtype_val hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have : LocallyCompactSpace UK := hUK.locallyCompactSpace
  have : SecondCountableTopology UK := IsEmbedding.subtypeVal.secondCountableTopology
  let _ : IsFiniteMeasureOnCompacts (ξ.comap (subgroupDomainInclusion α K)) :=
    IsFiniteMeasureOnCompacts.comap' ξ (isOpenEmbedding_subgroupDomainInclusion α K hK).continuous
      (isOpenEmbedding_subgroupDomainInclusion α K hK).measurableEmbedding
  obtain ⟨P₀, hP₀⟩ := semisimpleDescentPushforward α ν hval μ
  let b := Homeomorph.mulRight (s : Rˣ)
  have hb : MeasurePreserving b μ μ := measurePreserving_mul_right μ (s : Rˣ)
  have hP₁ := isTestPushforward_comp_homeomorph hP₀ b hb
  let ι : K × UK → Rˣ × U := Prod.map Subtype.val (subgroupDomainInclusion α K)
  have hι : IsOpenEmbedding ι :=
    hK.isOpenEmbedding_subtypeVal.prodMap (isOpenEmbedding_subgroupDomainInclusion α K hK)
  have hid : IsOpenEmbedding (id : Rˣ → Rˣ) := IsOpenEmbedding.id
  have hP₂ := embeddedTestPushforward hι hid (μ.prod ξ) μ (b ∘ adjointConjugationOnUnits α)
    ((Hecke.TestFunction.pullback b.symm).toLinearMap.comp P₀)
    (by rw [range_id]; exact isClosed_univ)
    (by have h : Measure.comap id μ = μ := Measure.comap_id μ
        rw [h]; exact hP₁)
  have hmap : (id ∘ (b ∘ adjointConjugationOnUnits α) ∘ ι) =
      (Subtype.val : K → Rˣ) ∘ subgroupSliceConjugation α K s := by
    funext z
    exact (subgroupSliceConjugation_val α K s hα z).symm
  rw [hmap] at hP₂
  have hc : Continuous (subgroupSliceConjugation α K s) := by
    let _ : IsTopologicalGroup Rˣ := inferInstance
    exact continuous_subgroupSliceConjugation α K s
  obtain ⟨P, hP⟩ := SchwartzBruhat.IsTestPushforward.exists_openTarget
    hK.isOpenEmbedding_subtypeVal hc hP₂
  have hξ : ξ.comap (subgroupDomainInclusion α K) = ν.comap ((↑) : UK → S) :=
    Measure.comap_comap
      (fun _ hA => (isOpenEmbedding_subgroupDomainInclusion α K hK).measurableEmbedding.measurableSet_image.mpr hA)
      Subtype.val_injective
      (fun _ hA => hU.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hA) ν
  have hprod : (μ.prod ξ).comap ι = (μ.comap ((↑) : K → Rˣ)).prod (ν.comap ((↑) : UK → S)) := by
    rw [← hξ]
    exact comap_prodMap_eq hK.isOpenEmbedding_subtypeVal.measurableEmbedding
      (isOpenEmbedding_subgroupDomainInclusion α K hK).measurableEmbedding μ ξ
  rw [hprod] at hP
  exact ⟨P, hP⟩

end Descent

section SliceSymmetry

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R] (α : R ≃ₐ[F] R)
  (K : Subgroup Rˣ)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K

/-- The units of the fixed algebra `S` whose image in `Rˣ` lies in `K`. -/
def subgroupFixedUnits : Subgroup Sˣ :=
  K.comap (Units.map (adjointFixedAlgebra α).val.toMonoidHom)

/-- A unit of `S` lying in `K`, as an element of `K`. -/
def subgroupFixedUnitsInclusion (u : subgroupFixedUnits α K) : K :=
  ⟨Units.map (adjointFixedAlgebra α).val.toMonoidHom (u : Sˣ), u.property⟩

omit [CompleteSpace R] in
/-- Conjugating a point of the descent domain by a unit `u` of `S` conjugates its unit
`1 + y` by the image of `u`. -/
theorem adjointSliceUnit_conjugation (u : Sˣ) {y : S} (hy : y ∈ U)
    (hy' : UnitConjugation.conjugationHomeomorph u y ∈ U) :
    adjointSliceUnit α ⟨_, hy'⟩ =
      Units.map (adjointFixedAlgebra α).val.toMonoidHom u * adjointSliceUnit α ⟨y, hy⟩ *
        (Units.map (adjointFixedAlgebra α).val.toMonoidHom u)⁻¹ := by
  let v := Units.map (adjointFixedAlgebra α).val.toMonoidHom u
  apply Units.ext
  simp only [Units.val_mul, adjointSliceUnit_val]
  change 1 + v.val * y.val * ((v⁻¹ : Rˣ) : R) = v.val * (1 + y.val) * ((v⁻¹ : Rˣ) : R)
  rw [mul_add, mul_one, add_mul, Units.mul_inv]

omit [CompleteSpace R] in
/-- Conjugation by a unit of `S` lying in `K` preserves the subgroup descent domain. -/
theorem mem_subgroupConjugationDomain_conj_iff (u : Sˣ) (hu : u ∈ subgroupFixedUnits α K)
    (y : S) : y ∈ UK ↔ UnitConjugation.conjugationHomeomorph u y ∈ UK := by
  have key (w : Sˣ) (hw : w ∈ subgroupFixedUnits α K) (x : S) (hx : x ∈ UK) :
      UnitConjugation.conjugationHomeomorph w x ∈ UK := by
    obtain ⟨hxU, hxK⟩ := hx
    have hxU' := adjointConjugationDomain_conjugation α w hxU
    refine ⟨hxU', ?_⟩
    rw [adjointSliceUnit_conjugation α w hxU hxU']
    exact K.mul_mem (K.mul_mem hw hxK) (K.inv_mem hw)
  refine ⟨key u hu y, fun hy => ?_⟩
  have h := key u⁻¹ ((subgroupFixedUnits α K).inv_mem hu) _ hy
  rwa [← UnitConjugation.conjugationHomeomorph_symm u, Homeomorph.symm_apply_apply] at h

/-- Conjugation by a unit of `S` lying in `K`, restricted to the subgroup descent domain. -/
def subgroupSliceHomeomorph (u : subgroupFixedUnits α K) : UK ≃ₜ UK :=
  (UnitConjugation.conjugationHomeomorph (u : Sˣ)).subtype
    (mem_subgroupConjugationDomain_conj_iff α K u u.property)

omit [CompleteSpace R] in
theorem subgroupSliceConjugation_left (s a : K) (z : K × UK) :
    subgroupSliceConjugation α K s (a * z.1, z.2) =
      Distribution.conjugationHomeomorph a (subgroupSliceConjugation α K s z) := by
  simp only [subgroupSliceConjugation, Distribution.conjugationHomeomorph_apply]
  group

omit [CompleteSpace R] in
theorem subgroupSliceConjugation_right (s : K)
    (hα : ∀ g : Rˣ, Units.map α.toMonoidHom g = (s : Rˣ) * g * (s : Rˣ)⁻¹)
    (u : subgroupFixedUnits α K) (z : K × UK) :
    subgroupSliceConjugation α K s
        (z.1 * (subgroupFixedUnitsInclusion α K u)⁻¹, subgroupSliceHomeomorph α K u z.2) =
      subgroupSliceConjugation α K s z := by
  let v : Rˣ := Units.map (adjointFixedAlgebra α).val.toMonoidHom (u : Sˣ)
  have hv : Units.map α.toMonoidHom v = v :=
    Units.ext ((u : Sˣ).val.property : α v.val = v.val)
  have hsv : (s : Rˣ) * v = v * s := by
    have h := hα v
    rw [hv] at h
    calc (s : Rˣ) * v = (s * v * (s : Rˣ)⁻¹) * s := by group
      _ = v * s := by rw [← h]
  apply Subtype.ext
  have hm : ((subgroupSliceUnit α K (subgroupSliceHomeomorph α K u z.2) : K) : Rˣ) =
      v * (subgroupSliceUnit α K z.2 : Rˣ) * v⁻¹ :=
    adjointSliceUnit_conjugation α (u : Sˣ) z.2.property.fst
      (subgroupSliceHomeomorph α K u z.2).property.fst
  set m : Rˣ := (subgroupSliceUnit α K z.2 : Rˣ)
  change ((z.1 : Rˣ) * v⁻¹) *
      ((s : Rˣ) * (subgroupSliceUnit α K (subgroupSliceHomeomorph α K u z.2) : Rˣ)) *
      ((z.1 : Rˣ) * v⁻¹)⁻¹ = (z.1 : Rˣ) * ((s : Rˣ) * m) * (z.1 : Rˣ)⁻¹
  rw [hm]
  calc _ = (z.1 : Rˣ) * v⁻¹ * ((s : Rˣ) * v) * m * (z.1 : Rˣ)⁻¹ := by group
    _ = (z.1 : Rˣ) * v⁻¹ * (v * s) * m * (z.1 : Rˣ)⁻¹ := by rw [hsv]
    _ = _ := by group

theorem subgroupSliceHomeomorph_measurePreserving [MeasurableSpace S] [BorelSpace S]
    (hK : IsOpen (K : Set Rˣ)) (ν : Measure S) (u : subgroupFixedUnits α K)
    (hν : MeasurePreserving (UnitConjugation.conjugationHomeomorph (u : Sˣ)) ν ν) :
    MeasurePreserving (subgroupSliceHomeomorph α K u) (ν.comap Subtype.val)
      (ν.comap Subtype.val) := by
  let e := subgroupSliceHomeomorph α K u
  let c := UnitConjugation.conjugationHomeomorph (u : Sˣ)
  let j : UK → S := Subtype.val
  have hU := isOpen_subgroupConjugationDomain α K hK
  have hj := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hrange : range j = UK := Subtype.range_coe
  have hpre : c ⁻¹' UK = UK :=
    Set.ext fun y => (mem_subgroupConjugationDomain_conj_iff α K u u.property y).symm
  refine ⟨e.continuous.measurable, ?_⟩
  change (ν.comap j).map e = ν.comap j
  apply hj.map_injective
  rw [map_map hj.measurable e.continuous.measurable, show j ∘ e = c ∘ j from rfl,
    ← map_map hν.measurable hj.measurable, hj.map_comap, hrange, ← hpre,
    ← restrict_map hν.measurable hU.measurableSet, hν.map_eq, hpre]

/-- A clopen subset of the descent domain meets the subgroup descent domain in a clopen
set. -/
theorem isClopen_inter_subgroupConjugationDomain (hK : IsOpen (K : Set Rˣ)) {C : Set S}
    (hC : IsClopen C) (hCU : C ⊆ U) : IsClopen (C ∩ UK) := by
  refine ⟨?_, hC.isOpen.inter (isOpen_subgroupConjugationDomain α K hK)⟩
  let W : Set S := {y | (1 + y.val : R) ∈ Units.val '' ((K : Set Rˣ)ᶜ)}
  have hW : IsOpen W := by
    have hKc : IsOpen ((K : Set Rˣ)ᶜ) := (K.isClosed_of_isOpen hK).isOpen_compl
    exact (Units.isOpenEmbedding_val.isOpenMap _ hKc).preimage
      (continuous_const.add continuous_subtype_val)
  have h : C ∩ UK = C \ W := by
    ext y
    constructor
    · rintro ⟨hyC, hyU, hyK⟩
      refine ⟨hyC, ?_⟩
      rintro ⟨w, hw, hwy⟩
      apply hw
      have : w = adjointSliceUnit α ⟨y, hyU⟩ := Units.ext (by rw [hwy, adjointSliceUnit_val])
      rw [this]
      exact hyK
    · rintro ⟨hyC, hyW⟩
      refine ⟨hyC, hCU hyC, ?_⟩
      by_contra hK'
      exact hyW ⟨_, hK', adjointSliceUnit_val α ⟨y, hCU hyC⟩⟩
  rw [h]
  exact hC.isClosed.sdiff hW

omit [CompleteSpace R] in
theorem zero_mem_subgroupConjugationDomain (h0 : (0 : S) ∈ U) : (0 : S) ∈ UK := by
  refine ⟨h0, ?_⟩
  have : adjointSliceUnit α ⟨0, h0⟩ = 1 := Units.ext (by simp)
  rw [this]
  exact K.one_mem

end SliceSymmetry

section DescentDistribution

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [NormedRing R]
  [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R] (α : R ≃ₐ[F] R)
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [MeasurableSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)]
  (K : Subgroup Rˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K

/-- Pullback of a conjugation-invariant distribution on `K` along the subgroup descent map is
Haar measure on `K` tensored with a distribution on the slice invariant under the units of
`S` lying in `K`. -/
def SubgroupSemisimpleDescentDistributionStatement (μK : Measure K)
    [IsFiniteMeasureOnCompacts μK] (ν : Measure S) (D : Distribution K) : Prop :=
  have := ‹BorelSpace (adjointFixedAlgebra α)›;
  have := ‹BorelSpace Rˣ›;
  have := ‹CompleteSpace R›;
  IsOpen (K : Set Rˣ) →
  (∀ g : Rˣ, Units.map α.toMonoidHom g = (s : Rˣ) * g * (s : Rˣ)⁻¹) →
  ∀ P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K,
    SchwartzBruhat.IsTestPushforward (μK.prod (ν.comap Subtype.val)) μK
      (subgroupSliceConjugation α K s) P →
    Distribution.IsConjugationInvariant D →
    (∀ u : Sˣ, MeasurePreserving (UnitConjugation.conjugationHomeomorph u) ν ν) →
    ∃ T : Distribution UK,
      D.comp P = Distribution.tensor (Distribution.ofMeasure μK) T ∧
      ∀ u : subgroupFixedUnits α K,
        Distribution.pushforward (subgroupSliceHomeomorph α K u) T = T

theorem subgroupSemisimpleDescentDistribution [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [SecondCountableTopology K]
    [SecondCountableTopology (adjointFixedAlgebra α)] (μK : Measure K) [μK.IsHaarMeasure]
    [μK.IsMulRightInvariant] (ν : Measure S) [SFinite (ν.comap (Subtype.val : UK → S))]
    (D : Distribution K) :
    SubgroupSemisimpleDescentDistributionStatement α K s μK ν D := by
  intro hK hα P hP hD hν
  have : SecondCountableTopology UK := IsEmbedding.subtypeVal.secondCountableTopology
  let ρ := ν.comap (Subtype.val : UK → S)
  let Q := D.comp P
  have hLeft : Distribution.IsLeftInvariantInFirstFactor Q := by
    intro a
    let e := (Homeomorph.mulLeft a).prodCongr (Homeomorph.refl UK)
    let E := Distribution.conjugationHomeomorph a
    have he : MeasurePreserving e (μK.prod ρ) (μK.prod ρ) :=
      (measurePreserving_mul_left μK a).prod (MeasurePreserving.id ρ)
    have hE : MeasurePreserving E μK μK :=
      (measurePreserving_mul_right μK _).comp (measurePreserving_mul_left μK a)
    ext f
    change D (P (pullback e f)) = D (P f)
    rw [hP.pullback (μK.prod ρ) μK e E he hE (subgroupSliceConjugation_left α K s a),
      ← Distribution.pushforward_apply, hD a]
  obtain ⟨T, hT, _⟩ := Distribution.haarTensorFactorization μK Q hLeft
  refine ⟨T, hT, fun u => ?_⟩
  let w : K := subgroupFixedUnitsInclusion α K u
  let e := (Homeomorph.mulRight w⁻¹).prodCongr (subgroupSliceHomeomorph α K u)
  apply Distribution.pushforward_eq_of_haarTensor_symmetry μK hT w⁻¹
  have he : MeasurePreserving e (μK.prod ρ) (μK.prod ρ) :=
    (measurePreserving_mul_right μK w⁻¹).prod
      (subgroupSliceHomeomorph_measurePreserving α K hK ν u (hν u))
  ext f
  change D (P (pullback e f)) = D (P f)
  rw [hP.pullback (μK.prod ρ) μK e (Homeomorph.refl K) he (MeasurePreserving.id μK)
    (subgroupSliceConjugation_right α K s hα u)]
  congr 1

end DescentDistribution

section Cutoff

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
  [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
  (α : R ≃ₐ[F] R)
  [IsUltrametricDist R] [SecondCountableTopology R] [LocallyCompactSpace R]
  [TotallyDisconnectedSpace R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [MeasurableSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)]
  (K : Subgroup Rˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K

/-- **Semisimple descent for an open subgroup of the units.** Let `K` be an open subgroup of
`Rˣ`, `s ∈ K` with `α` conjugation by `s` semisimple, and `D` a distribution on `K` invariant
under conjugation by `K`. Pulled back along the map `(g, y) ↦ g s (1 + y) g⁻¹` it is Haar
measure on `K` tensored with a distribution `T` on the slice, and cutting `T` off to a clopen
neighborhood `C` of zero gives a distribution `T₀` on `S`, supported in `C`, invariant under
conjugation by the units of `S` lying in `K`, and agreeing with `T` on tests supported in
`C`. -/
def SubgroupSemisimpleDescentStatement (μ : Measure Rˣ) [IsFiniteMeasureOnCompacts μ]
    (ν : Measure S) (D : Distribution K) : Prop :=
  have := ‹TotallyDisconnectedSpace R›;
  have := ‹LocallyCompactSpace R›;
  have := ‹SecondCountableTopology R›;
  have := ‹IsUltrametricDist R›;
  have := ‹IsUltrametricDist F›;
  have := ‹BorelSpace (adjointFixedAlgebra α)›;
  have := ‹BorelSpace Rˣ›;
  have := ‹CompleteSpace R›;
  ∀ hK : IsOpen (K : Set Rˣ),
  (∀ g : Rˣ, Units.map α.toMonoidHom g = (s : Rˣ) * g * (s : Rˣ)⁻¹) →
  Module.End.IsSemisimple α.toLinearMap →
  Distribution.IsConjugationInvariant D →
  (∀ u : Sˣ, MeasurePreserving (UnitConjugation.conjugationHomeomorph u) ν ν) →
  ∃ (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    (T₀ : Distribution S) (C : Set S),
    IsClopen C ∧ 0 ∈ C ∧ C ⊆ UK ∧
    SchwartzBruhat.IsTestPushforward
      ((μ.comap ((↑) : K → Rˣ)).prod (ν.comap ((↑) : UK → S))) (μ.comap ((↑) : K → Rˣ))
      (subgroupSliceConjugation α K s) P ∧
    (letI : IsFiniteMeasureOnCompacts (μ.comap ((↑) : K → Rˣ)) :=
        IsFiniteMeasureOnCompacts.comap' μ continuous_subtype_val
          hK.isOpenEmbedding_subtypeVal.measurableEmbedding
     D.comp P = Distribution.tensor (Distribution.ofMeasure (μ.comap ((↑) : K → Rˣ))) T) ∧
    (∀ u ∈ subgroupFixedUnits α K,
      Distribution.pushforward (UnitConjugation.conjugationHomeomorph u) T₀ = T₀) ∧
    T₀ ∈ Distribution.supportedOn C ∧
    ∀ f : SchwartzBruhat UK, support (f : UK → ℂ) ⊆ Subtype.val ⁻¹' C →
      T₀ (SchwartzBruhat.extendZero (isOpen_subgroupConjugationDomain α K hK) f) = T f

theorem subgroupSemisimpleDescent (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure S) [ν.IsAddHaarMeasure] (hval : IsOpenEmbedding (Units.val : Rˣ → R))
    (D : Distribution K) : SubgroupSemisimpleDescentStatement α K s μ ν D := by
  intro hK hα hss hD hν
  have hUK := isOpen_subgroupConjugationDomain α K hK
  have : LocallyCompactSpace Rˣ := hval.locallyCompactSpace
  have : T2Space Rˣ := hval.isEmbedding.t2Space
  have : SecondCountableTopology Rˣ := hval.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace Rˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : LocallyCompactSpace K := hK.locallyCompactSpace
  have : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  let _ : ProperSpace S := FiniteDimensional.proper F S
  have : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology UK := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace UK := hUK.locallyCompactSpace
  let _ : IsFiniteMeasureOnCompacts (ν.comap (Subtype.val : UK → S)) :=
    IsFiniteMeasureOnCompacts.comap' ν continuous_subtype_val
      hUK.isOpenEmbedding_subtypeVal.measurableEmbedding
  let μK := μ.comap ((↑) : K → Rˣ)
  let _ : μK.IsHaarMeasure :=
    IsHaarMeasure.comap (mH := inferInstance) μ (f := K.subtype) hK.isOpenEmbedding_subtypeVal
  let _ : μK.IsMulRightInvariant :=
    IsMulRightInvariant.comap μ (f := K.subtype) hK.isOpenEmbedding_subtypeVal.measurableEmbedding
  obtain ⟨P, hP⟩ := exists_subgroupDescentPushforward α K s ν μ hval hK hα
  obtain ⟨T, hT, hinv⟩ :=
    subgroupSemisimpleDescentDistribution α K s μK ν D hK hα P hP hD hν
  obtain ⟨C, hC, hzero, hCU, hstable⟩ := semisimpleClopenDomain α hss
  have hCK := isClopen_inter_subgroupConjugationDomain α K hK hC hCU
  have hCKU : C ∩ UK ⊆ UK := inter_subset_right
  let T₀ := Distribution.clopenCutoff hCK hCKU T
  obtain ⟨hsupp, hagree, hcast⟩ := Distribution.clopenCutoff_spec hCK hCKU T
  have hT₀ : ∀ u ∈ subgroupFixedUnits α K,
      Distribution.pushforward (UnitConjugation.conjugationHomeomorph u) T₀ = T₀ := by
    intro z hz
    let e := UnitConjugation.conjugationHomeomorph z
    have hCstable (x : S) : x ∈ C ∩ UK ↔ e x ∈ C ∩ UK := by
      have hC' : x ∈ C ↔ e x ∈ C := by
        refine ⟨hstable z x, fun hx => ?_⟩
        have h := hstable z⁻¹ (e x) hx
        rw [← UnitConjugation.conjugationHomeomorph_symm z, e.symm_apply_apply] at h
        exact h
      rw [mem_inter_iff, mem_inter_iff, hC', mem_subgroupConjugationDomain_conj_iff α K z hz x]
    rw [hcast e (subgroupSliceHomeomorph α K ⟨z, hz⟩) (fun _ => rfl) hCstable, hinv ⟨z, hz⟩]
  exact ⟨P, T, T₀, C ∩ UK, hCK, ⟨hzero, zero_mem_subgroupConjugationDomain α K (hCU hzero)⟩,
    hCKU, hP, hT, hT₀, hsupp, hagree hUK⟩

end Cutoff

end Langlands.BaseChange
