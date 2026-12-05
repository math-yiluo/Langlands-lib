import Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDescent
import Langlands.BaseChange.TwistedCharacter.CompactNormDescentWitness
import Langlands.BaseChange.TwistedCharacter.RestrictedDescentPushforward

/-!
# Compact descent witnesses for an open subgroup of the units

Let `K` be an open subgroup of the unit group of a finite-dimensional ultrametric normed algebra
`A`. Small norm congruence levels of `Aˣ` lie in `K` and are compact open subgroups of `K`
(`subgroupNormUnit`). This module transfers to the group `K` three steps of the compact analysis
of a semisimple descent that the Library carries out for a group containing all of `Aˣ`:
smoothing tests on `K` by sums of compact traces on a norm congruence level
(`subgroupNormTraceSmoothing`), the compact conjugation pushforward about a semisimple element
(`subgroupCompactDescentPushforward`), and the compact trace witness of a nonzero slice trace
(`subgroupCompactNormDescentWitness`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis UnitConjugation Character Set Function
  Filter Metric _root_.Topology
open scoped _root_.Topology

universe u v uW

section Level

variable {A : Type*} [NormedRing A] [IsUltrametricDist A] (K : Subgroup Aˣ)
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

/-- The norm congruence level `{k | ‖k - 1‖ ≤ r}` of `Aˣ`, as an open subgroup of `K`. -/
def subgroupNormUnit : OpenSubgroup K :=
  (normUnitOpenSubgroup (A := A) hr hr₁).comap K.subtype continuous_subtype_val

theorem mem_subgroupNormUnit {x : K} :
    x ∈ subgroupNormUnit K hr hr₁ ↔ (x : Aˣ) ∈ normUnitCongruence (R := A) hr.le hr₁ :=
  Iff.rfl

variable (hKr : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ K)

/-- When the norm congruence level lies in `K`, it is the same topological group inside `Aˣ` and
inside `K`. -/
def subgroupNormUnitEquiv :
    normUnitOpenSubgroup (A := A) hr hr₁ ≃ₜ* subgroupNormUnit K hr hr₁ where
  toFun k := ⟨⟨k.val, hKr k.property⟩, k.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem subgroupNormUnitEquiv_apply_val_val (k : normUnitOpenSubgroup (A := A) hr hr₁) :
    ((subgroupNormUnitEquiv K hr hr₁ hKr k).val : Aˣ) = k.val :=
  rfl

@[simp]
theorem subgroupNormUnitEquiv_symm_apply_val (x : subgroupNormUnit K hr hr₁) :
    ((subgroupNormUnitEquiv K hr hr₁ hKr).symm x).val = x.val.val :=
  rfl

include hKr in
theorem isCompact_subgroupNormUnit [ProperSpace A] :
    IsCompact (subgroupNormUnit K hr hr₁ : Set K) := by
  have h : (subgroupNormUnit K hr hr₁ : Set K) =
      Subtype.val ⁻¹' (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) := rfl
  rw [h, IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe])]
  exact isCompact_normUnitCongruence hr.le hr₁

/-- An open subgroup of `Aˣ` contains every sufficiently small norm congruence level. -/
theorem exists_normUnitCongruence_subset_subgroup [CompleteSpace A] (hK : IsOpen (K : Set Aˣ)) :
    ∃ ε > (0 : ℝ), ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1), r ≤ ε →
      (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ K := by
  obtain ⟨ε, hε, hε₁, hεK⟩ := exists_normUnitCongruence_subset (hK.mem_nhds K.one_mem)
  refine ⟨ε, hε, fun r hr hr₁ hrε x hx => hεK ?_⟩
  exact (show ‖(x : A) - 1‖ ≤ r from hx).trans hrε

end Level

section TraceSum

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- A finite sum of compact traces whose characters add up to a multiple of the indicator of a
compact open subgroup `J` acts as the identity, by convolution, on tests right invariant under
`J`. -/
private theorem traceSum_smooths (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G)
    (K J : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hJ : IsCompact (J : Set G)) (hJK : J ≤ K)
    (hf : ∀ j : J, ∀ g, f (g * j.val) = f g)
    {I : Type*} (S : Finset I) (τ : I → SmoothRep.{0, _, _} ℂ K)
    [∀ j, FiniteDimensional ℂ (τ j)] (n : ℕ) (hn : n ≠ 0)
    (hSum : ∀ k : K, ∑ j ∈ S, (τ j).representation.character k =
      (J : Set G).indicator (fun _ => (n : ℂ)) k.val) :
    let a : ℂ := (ν.real (J : Set G) : ℂ)⁻¹ / n
    Hecke.TestFunction.convolution ν f (∑ j ∈ S, a •
      Character.compactTraceCosetTest K hK (τ j).representation (τ j).isSmooth 1) = f := by
  classical
  intro a
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hTest : (∑ j ∈ S, a •
      Character.compactTraceCosetTest K hK (τ j).representation (τ j).isSmooth 1) =
      Hecke.HeckeAlgebra.normalizedIndicator ν J hJ := by
    apply Hecke.TestFunction.ext
    intro g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Hecke.HeckeAlgebra.normalizedIndicator_apply, Character.compactTraceCosetTest,
      Hecke.TestFunction.leftTranslate_one]
    by_cases hg : g ∈ K
    · let k : K := ⟨g, hg⟩
      have he (j : I) : SchwartzBruhat.extendZero K.isOpen
          (Character.compactTraceTest (τ j).representation (τ j).isSmooth) g =
          (τ j).representation.character k := by
        rw [SchwartzBruhat.extendZero_apply_of_mem K.isOpen _ hg, Character.compactTraceTest_apply]
        rfl
      simp only [he, ← Finset.mul_sum, hSum]
      by_cases hj : g ∈ J
      · simp only [show k.val = g from rfl, indicator_of_mem hj, mul_one]
        exact div_mul_cancel₀ _ hn'
      · simp [show k.val = g from rfl, indicator_of_notMem hj]
    · have hnot : g ∉ J := fun hj => hg (hJK hj)
      simp [SchwartzBruhat.extendZero_apply_of_not_mem K.isOpen _ hg, indicator_of_notMem hnot]
  rw [hTest]
  exact Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant ν J hJ f hf

end TraceSum

section Smoothing

variable {F : Type u} {A : Type v} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [NormedRing A] [IsUltrametricDist A] [NormedAlgebra F A] [ProperSpace A]
  [MeasurableSpace A] [MeasurableSpace Aˣ]
  (K : Subgroup Aˣ) [T2Space K] [MeasurableSpace K]

local notation "L(" h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)

/-- Norm congruence character sums inside an open subgroup `K` of `Aˣ` smooth every test on `K`
on the right, with the frequency orbits of the norm congruence level. -/
def SubgroupNormTraceSmoothingStatement {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (ν : Measure K) [ν.IsHaarMeasure] [CompleteSpace F] [FiniteDimensional F A]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A] [BorelSpace Aˣ]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K] [BorelSpace K] : Prop :=
  IsOpen (K : Set Aˣ) →
  ExponentialProductStraighteningStatement F A →
  (∀ k : Aˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z) →
  ∃ c : ℝ, ∃ hc : 1 ≤ c, ∃ ε > (0 : ℝ), max 1 ‖(1 : A)‖ * (c * ε) < 1 ∧
    ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hcr : c * r < 1), r ≤ ε →
    ∀ hKr : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ K,
      let K₀ := normUnitOpenSubgroup (A := A) hr hr₁
      let K' := subgroupNormUnit K hr hr₁
      let hK' := isCompact_subgroupNormUnit K hr hr₁ hKr
      let E := subgroupNormUnitEquiv K hr hr₁ hKr
      let B := normUnitCongruence (R := A) (mul_nonneg (zero_le_one.trans hc) hr.le) hcr
      ∀ f : SchwartzBruhat K,
        ∃ (s : ℝ) (hs : 0 < s), s < 1 ∧
        ∃ (I : Type v) (S : Finset I) (z : I → A) (J : I → Finset (AddChar L(hr) ℂ))
          (τ : I → SmoothRep.{0, v, v} ℂ K') (hFD : ∀ j, FiniteDimensional ℂ (τ j)) (a : ℂ),
          (∀ j ∈ S, z j ∈ he.annihilator (L(hs) : Set A)) ∧
          (∀ j ∈ S, (J j : Set (AddChar L(hr) ℂ)) = latticeCharacterOrbit he L(hr) B (z j)) ∧
          (∀ j ∈ S, ∀ (x : L(hr)) (k : K₀), (k.val : A) = NormedSpace.exp (x : A) →
            (τ j).representation.character (E k) = ∑ χ ∈ J j, χ x) ∧
          letI : ∀ j, FiniteDimensional ℂ (τ j) := hFD
          Hecke.TestFunction.convolution ν f (∑ j ∈ S, a •
            Character.compactTraceCosetTest K' hK' (τ j).representation (τ j).isSmooth 1) = f

theorem subgroupNormTraceSmoothing {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (μ : Measure A) [μ.IsAddHaarMeasure] (ν : Measure K) [ν.IsHaarMeasure]
    [CompleteSpace F] [FiniteDimensional F A] [SecondCountableTopology A] [CompactOpenExhaustion A]
    [BorelSpace A] [BorelSpace Aˣ] [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace K] :
    SubgroupNormTraceSmoothingStatement (F := F) K he ν := by
  classical
  intro hK hStraighten hInv
  obtain ⟨c, hc, ε, hε, hsmall, hExpansion⟩ :=
    normUnitLevelTraceExpansion (F := F) he μ hStraighten hInv
  refine ⟨c, hc, ε, hε, hsmall, fun r hr hr₁ hcr hεr hKr => ?_⟩
  let K₀ := normUnitOpenSubgroup (A := A) hr hr₁
  let K' := subgroupNormUnit K hr hr₁
  let hK' := isCompact_subgroupNormUnit K hr hr₁ hKr
  let E := subgroupNormUnitEquiv K hr hr₁ hKr
  change ∀ f : SchwartzBruhat K, _
  intro f
  obtain ⟨U, _, _, hU⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance K {f} K'
  have hfU := (hU f (Finset.mem_singleton_self f)).2
  have hIn : Subtype.val '' (U : Set K) ∈ 𝓝 (1 : Aˣ) :=
    (hK.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, U.one_mem, rfl⟩
  obtain ⟨s, hs, hs₁, hsU⟩ := exists_normUnitCongruence_subset hIn
  let N := normUnitOpenSubgroup (A := A) hs hs₁
  let J₀ := subgroupNormUnit K hr hr₁ ⊓ subgroupNormUnit K hs hs₁
  have hJ₀c : IsCompact (J₀ : Set K) := by
    change IsCompact ((K' : Set K) ∩ (subgroupNormUnit K hs hs₁ : Set K))
    exact hK'.inter_right (subgroupNormUnit K hs hs₁).isClosed
  have hJ₀K : J₀ ≤ K' := inf_le_left
  have hJ₀U : J₀ ≤ U := by
    intro x hx
    obtain ⟨y, hyU, hyx⟩ := hsU hx.2
    rwa [← Subtype.ext hyx]
  obtain ⟨I, S, z, J, τ, n, hn, hz, hOrbit, hFD, hEval, hSum⟩ :=
    hExpansion r hr hr₁ hcr hεr s hs hs₁
  let τ' (j : I) : SmoothRep.{0, v, v} ℂ K' := SmoothRep.of
    ((τ j).representation.comp E.symm.toMonoidHom)
    (isSmooth_comp E.symm.toMonoidHom E.symm.continuous (τ j).isSmooth)
  let hFD' (j : I) : FiniteDimensional ℂ (τ' j) := hFD j
  let : ∀ j, FiniteDimensional ℂ (τ' j) := hFD'
  let a : ℂ := (ν.real (J₀ : Set K) : ℂ)⁻¹ / n
  have hChar (j : I) (k : K') : (τ' j).representation.character k =
      (τ j).representation.character (E.symm k) := rfl
  refine ⟨s, hs, hs₁, I, S, z, J, τ', hFD', a, hz, hOrbit, ?_, ?_⟩
  · intro j hj x k hk
    rw [hChar, E.symm_apply_apply]
    exact hEval j hj x k hk
  have hMem (k : K') : E.symm k ∈ unitCongruenceLevel hr hr₁ hs hs₁ ↔ k.val ∈ J₀ := by
    constructor
    · intro hk
      exact ⟨k.property, hk⟩
    · intro hk
      exact hk.2
  have hSum' (k : K') : ∑ j ∈ S, (τ' j).representation.character k =
      (J₀ : Set K).indicator (fun _ => (n : ℂ)) k.val := by
    simp only [hChar]
    refine (hSum (E.symm k)).trans ?_
    by_cases hk : k.val ∈ J₀
    · rw [indicator_of_mem hk, indicator_of_mem ((hMem k).mpr hk)]
    · rw [indicator_of_notMem hk, indicator_of_notMem (mt (hMem k).mp hk)]
  exact traceSum_smooths ν f K' J₀ hK' hJ₀c hJ₀K
    (fun j g => hfU ⟨j.val, hJ₀U j.property⟩ g) S τ' n hn hSum'

end Smoothing

section CompactSlice

variable {F A : Type*} [NontriviallyNormedField F] [ProperSpace F]
  [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
  [IsUltrametricDist A] (α : A ≃ₐ[F] A) (K : Subgroup Aˣ)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K

private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)

local notation "M" => normUnitCongruence (R := S) ht₀.le ht₁

omit [ProperSpace F] [CompleteSpace A] [FiniteDimensional F A] in
/-- A unit of a norm congruence level of `S` lies in the same norm congruence level of `A`. -/
theorem fixedUnit_mem_normUnitCongruence (m : M) :
    Units.map (adjointFixedAlgebra α).val.toMonoidHom (m : Sˣ) ∈
      normUnitCongruence (R := A) ht₀.le ht₁ :=
  m.property

variable (htK : (normUnitCongruence (R := A) ht₀.le ht₁ : Set Aˣ) ⊆ K)

/-- The inclusion of a norm congruence level of `S` into `K`, when the corresponding level of
`A` lies in `K`. -/
def subgroupNormSliceHom : M →* K :=
  ((Units.map (adjointFixedAlgebra α).val.toMonoidHom).comp (M).subtype).codRestrict K
    (fun m => htK (fixedUnit_mem_normUnitCongruence α ht₀ ht₁ m))

omit [ProperSpace F] [CompleteSpace A] [FiniteDimensional F A] in
@[simp]
theorem subgroupNormSliceHom_val (m : M) :
    ((subgroupNormSliceHom α K ht₀ ht₁ htK m : K) : Aˣ) =
      Units.map (adjointFixedAlgebra α).val.toMonoidHom (m : Sˣ) :=
  rfl

omit [ProperSpace F] [CompleteSpace A] [FiniteDimensional F A] in
theorem continuous_subgroupNormSliceHom : Continuous (subgroupNormSliceHom α K ht₀ ht₁ htK) :=
  ((continuous_subtype_val.units_map (adjointFixedAlgebra α).val.toMonoidHom).comp
    continuous_subtype_val).subtype_mk _

omit [CompleteSpace A] in
/-- The unit `1 + y` at the slice point `y = m - 1` is `m`. -/
theorem adjointSliceUnit_adjointNormSlice (htU : closedBall (0 : S) t ⊆ U) (m : M) :
    adjointSliceUnit α (adjointNormSlice α ht₀ ht₁ htU m) =
      Units.map (adjointFixedAlgebra α).val.toMonoidHom (m : Sˣ) := by
  apply Units.ext
  rw [adjointSliceUnit_val]
  change 1 + ((((m : Sˣ) : S) : A) - 1) = (((m : Sˣ) : S) : A)
  abel

/-- The additive coordinate `m - 1` on a norm congruence level of `S`, as a point of the
subgroup descent domain. -/
def subgroupNormSlice (htU : closedBall (0 : S) t ⊆ U) (m : M) : UK :=
  ⟨(adjointNormSlice α ht₀ ht₁ htU m).val, (adjointNormSlice α ht₀ ht₁ htU m).property, by
    change adjointSliceUnit α (adjointNormSlice α ht₀ ht₁ htU m) ∈ K
    rw [adjointSliceUnit_adjointNormSlice]
    exact htK (fixedUnit_mem_normUnitCongruence α ht₀ ht₁ m)⟩

theorem isOpenEmbedding_subgroupNormSlice (htU : closedBall (0 : S) t ⊆ U)
    (hK : IsOpen (K : Set Aˣ)) :
    IsOpenEmbedding (subgroupNormSlice α K ht₀ ht₁ htK htU) := by
  apply IsOpenEmbedding.of_comp _ (isOpenEmbedding_subgroupDomainInclusion α K hK)
  exact isOpenEmbedding_adjointNormSlice α ht₀ ht₁ htU

omit [CompleteSpace A] in
theorem subgroupSliceUnit_subgroupNormSlice (htU : closedBall (0 : S) t ⊆ U) (m : M) :
    subgroupSliceUnit α K (subgroupNormSlice α K ht₀ ht₁ htK htU m) =
      subgroupNormSliceHom α K ht₀ ht₁ htK m :=
  Subtype.ext (adjointSliceUnit_adjointNormSlice α ht₀ ht₁ htU m)

omit [CompleteSpace A] in
/-- On the compact slice, the subgroup conjugation map is the compact slice conjugation. -/
theorem subgroupSliceConjugation_compact (htU : closedBall (0 : S) t ⊆ U) (K' : OpenSubgroup K)
    (s : K) :
    subgroupSliceConjugation α K s ∘
        Prod.map (Subtype.val : K' → K) (subgroupNormSlice α K ht₀ ht₁ htK htU) =
      Character.compactSliceConjugation K' (subgroupNormSliceHom α K ht₀ ht₁ htK) s := by
  funext z
  change z.1.val * (s * subgroupSliceUnit α K (subgroupNormSlice α K ht₀ ht₁ htK htU z.2)) *
    z.1.val⁻¹ = _
  rw [subgroupSliceUnit_subgroupNormSlice]
  rfl

end CompactSlice

section TestExtensionId

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem openEmbeddingTestExtension_id (f : SchwartzBruhat X) :
    openEmbeddingTestExtension (IsOpenEmbedding.id : IsOpenEmbedding (id : X → X)) f = f := by
  apply Hecke.TestFunction.ext
  intro x
  exact openEmbeddingTestExtension_apply (j := (id : X → X)) IsOpenEmbedding.id f x

end TestExtensionId

section CompactPushforward

variable {F A : Type*} [NontriviallyNormedField F] [ProperSpace F]
  [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [FiniteDimensional F A]
  [IsUltrametricDist A] [SecondCountableTopology A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] (α : A ≃ₐ[F] A) (K : Subgroup Aˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K

private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable [MeasurableSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)]
  [MeasurableSpace (adjointFixedAlgebra α)ˣ] [BorelSpace (adjointFixedAlgebra α)ˣ]

/-- The restriction of the subgroup descent pushforward to a compact open subgroup `K'` of `K`
and a norm congruence level `M` of `S` is a test pushforward of the compact slice conjugation
`(k, m) ↦ k (s m) k⁻¹`, with the product evaluation formula. -/
def SubgroupCompactDescentPushforwardStatement (μK : Measure K) [IsFiniteMeasureOnCompacts μK]
    (ρ : Measure S) [ρ.IsAddHaarMeasure] (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K)
    (D : Distribution K) (T : Distribution UK) : Prop :=
  ∀ hK : IsOpen (K : Set Aˣ),
  (∀ g : Aˣ, Units.map α.toMonoidHom g = (s : Aˣ) * g * (s : Aˣ)⁻¹) →
  SchwartzBruhat.IsTestPushforward (μK.prod (ρ.comap (Subtype.val : UK → S))) μK
    (subgroupSliceConjugation α K s) P →
  D.comp P = Distribution.tensor (Distribution.ofMeasure μK) T →
  ∀ (K' : OpenSubgroup K) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (htK : (normUnitCongruence (R := A) ht₀.le ht₁ : Set Aˣ) ⊆ K)
    (htU : closedBall (0 : S) t ⊆ U),
    ∃ Q : SchwartzBruhat (K' × normUnitCongruence (R := S) ht₀.le ht₁) →ₗ[ℂ] SchwartzBruhat K,
      SchwartzBruhat.IsTestPushforward ((μK.comap (Subtype.val : K' → K)).prod
        (ρ.comap (normUnitCoordinate (A := S) ht₀.le ht₁))) μK
        (Character.compactSliceConjugation K' (subgroupNormSliceHom α K ht₀ ht₁ htK) s) Q ∧
      ∀ (f : SchwartzBruhat K') (g : SchwartzBruhat (normUnitCongruence (R := S) ht₀.le ht₁)),
        D (Q (SchwartzBruhat.tensor f g)) = (∫ k, f k ∂(μK.comap (Subtype.val : K' → K))) *
          T (openEmbeddingTestExtension
            (isOpenEmbedding_subgroupNormSlice α K ht₀ ht₁ htK htU hK) g)

theorem subgroupCompactDescentPushforward (μK : Measure K) [IsFiniteMeasureOnCompacts μK]
    [SFinite μK] (ρ : Measure S) [ρ.IsAddHaarMeasure]
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (D : Distribution K)
    (T : Distribution UK) :
    SubgroupCompactDescentPushforwardStatement α K s μK ρ P D T := by
  intro hK hα hP hT K' t ht₀ ht₁ htK htU
  have hUK := isOpen_subgroupConjugationDomain α K hK
  let hval : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  let : ProperSpace A := FiniteDimensional.proper F A
  let : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  let : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology UK := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology K' := IsEmbedding.subtypeVal.secondCountableTopology
  let M := normUnitCongruence (R := S) ht₀.le ht₁
  let b := subgroupNormSlice α K ht₀ ht₁ htK htU
  have hb : IsOpenEmbedding b := isOpenEmbedding_subgroupNormSlice α K ht₀ ht₁ htK htU hK
  let : SecondCountableTopology M := hb.isEmbedding.secondCountableTopology
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht₀.le ht₁)
  let : LocallyCompactSpace UK := hUK.locallyCompactSpace
  have hSub := hUK.isOpenEmbedding_subtypeVal
  let ω := ρ.comap (Subtype.val : UK → S)
  let : IsFiniteMeasureOnCompacts ω :=
    IsFiniteMeasureOnCompacts.comap' ρ hSub.continuous hSub.measurableEmbedding
  let : IsFiniteMeasureOnCompacts (ω.comap b) :=
    IsFiniteMeasureOnCompacts.comap' ω hb.continuous hb.measurableEmbedding
  have ha : IsOpenEmbedding (Subtype.val : K' → K) := K'.isOpen.isOpenEmbedding_subtypeVal
  have hid : IsOpenEmbedding (id : K → K) := IsOpenEmbedding.id
  have hP' : SchwartzBruhat.IsTestPushforward (μK.prod ω) (μK.comap id)
      (subgroupSliceConjugation α K s) P := by
    have h : Measure.comap id μK = μK := Measure.comap_id μK
    rw [h]
    exact hP
  have hT' : (D.comp (openEmbeddingTestExtension hid)).comp P =
      Distribution.tensor (Distribution.ofMeasure μK) T := by
    rw [← hT]
    ext f
    change D (openEmbeddingTestExtension hid (P f)) = D (P f)
    rw [openEmbeddingTestExtension_id]
  obtain ⟨Q, hQ, hEval⟩ := restrictedDescentPushforward ha hb hid μK ω μK
    (subgroupSliceConjugation α K s) P D T (by rw [range_id]; exact isClosed_univ) hP' hT'
  have hbρ : ω.comap b = ρ.comap (normUnitCoordinate (A := S) ht₀.le ht₁) :=
    Measure.comap_comap (fun _ hA => hb.measurableEmbedding.measurableSet_image.mpr hA)
      Subtype.val_injective (fun _ hA => hSub.measurableEmbedding.measurableSet_image.mpr hA) ρ
  have hMap : id ∘ subgroupSliceConjugation α K s ∘ Prod.map (Subtype.val : K' → K) b =
      Character.compactSliceConjugation K' (subgroupNormSliceHom α K ht₀ ht₁ htK) s :=
    subgroupSliceConjugation_compact α K ht₀ ht₁ htK htU K' s
  rw [hMap, hbρ] at hQ
  exact ⟨Q, hQ, hEval⟩

end CompactPushforward

section Witness

variable {F : Type u} {A : Type v} {W : Type uW}
  [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F] [CharZero F]
  [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [ProperSpace A]
  [FiniteDimensional F A] [IsUltrametricDist A]
  [MeasurableSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [AddCommGroup W] [Module ℂ W]
  (α : A ≃ₐ[F] A) (K : Subgroup Aˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable [MeasurableSpace (adjointFixedAlgebra α)] [MeasurableSpace (adjointFixedAlgebra α)ˣ]
  (ν : Measure K) [ν.IsHaarMeasure]
  (ρ : Measure (adjointFixedAlgebra α))
  (π : Representation ℂ K W) (hπ : IsAdmissible π)

local notation "L(" h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)
local notation "D" => Character.distribution ν π hπ

/-- A nonzero compact trace on the slice of the subgroup descent produces an orbit type of a
norm congruence level of `K` with slice intertwining, self-intertwining, and a fixed vector at
a conjugated level. -/
def SubgroupCompactNormDescentWitnessStatement {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    [ν.IsMulRightInvariant] [ρ.IsAddHaarMeasure]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)ˣ] : Prop :=
  ∀ hK : IsOpen (K : Set Aˣ),
  (∀ g : Aˣ, Units.map α.toMonoidHom g = (s : Aˣ) * g * (s : Aˣ)⁻¹) →
  ExponentialProductStraighteningStatement F A →
  (∀ k : Aˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z) →
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : UK → S))) ν
    (subgroupSliceConjugation α K s) P →
  (D).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  ∃ (c : ℝ) (hc : 1 ≤ c), ∃ ε > (0 : ℝ), ∃ d > (0 : ℝ), max 1 ‖(1 : A)‖ * (c * ε) < 1 ∧
    ∀ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hcr : c * r < 1), r ≤ ε →
    ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ d →
    ∀ (hrK : (normUnitCongruence (R := A) hr.le hr₁ : Set Aˣ) ⊆ K)
      (htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ K)
      (htU : closedBall (0 : S) t ⊆ U),
      let K₀ := normUnitOpenSubgroup (A := A) hr hr₁
      let K' := subgroupNormUnit K hr hr₁
      let hK' := isCompact_subgroupNormUnit K hr hr₁ hrK
      let E := subgroupNormUnitEquiv K hr hr₁ hrK
      let B := normUnitCongruence (R := A) (mul_nonneg (zero_le_one.trans hc) hr.le) hcr
      let M := normUnitCongruence (R := S) ht.le ht₁
      let ι := subgroupNormSliceHom α K ht ht₁ htK
      let hι := continuous_subgroupNormSliceHom α K ht ht₁ htK
      let J := K'.comap ι hι
      letI : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
      let hb := isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK
      ∀ (σ : SmoothRep.{0, v, v} ℂ M) [FiniteDimensional ℂ σ],
        T (openEmbeddingTestExtension hb (compactTraceTest σ.representation σ.isSmooth)) ≠ 0 →
        ∃ (z : A) (O : Finset (AddChar L(hr) ℂ)) (τ : SmoothRep.{0, v, v} ℂ K')
          (hFD : FiniteDimensional ℂ τ),
          (O : Set (AddChar L(hr) ℂ)) = latticeCharacterOrbit he L(hr) B z ∧
          (∀ (x : L(hr)) (k : K₀), (k.val : A) = NormedSpace.exp (x : A) →
            τ.representation.character (E k) = ∑ χ ∈ O, χ x) ∧
          (∃ A₁ : Representation.IntertwiningMap (τ.representation.comp (compactSliceRestriction K' ι hι))
            (σ.representation.comp J.toSubgroup.subtype), A₁ ≠ 0) ∧
          letI : FiniteDimensional ℂ τ := hFD
          ∃ m : M,
            let y := s * ι m
            let J' := conjugateIntersection K' K' y
            D (compactTraceCosetTest K' hK' τ.representation τ.isSmooth y) ≠ 0 ∧
            (∃ A₂ : Representation.IntertwiningMap (τ.representation.comp J'.toSubgroup.subtype)
              (τ.representation.comp (conjugateIntersectionTransport K' K' y)), A₂ ≠ 0) ∧
            ∀ K₁ : OpenSubgroup K, fixedVectors π K₁.toSubgroup ≠ ⊥ →
              ∃ g : K, fixedVectors τ.representation (conjugateIntersection K₁ K' g).toSubgroup ≠ ⊥

set_option maxHeartbeats 1600000 in
theorem subgroupCompactNormDescentWitness {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    [ν.IsMulRightInvariant] [ρ.IsAddHaarMeasure]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)ˣ] :
    SubgroupCompactNormDescentWitnessStatement α K s ν ρ π hπ he P T := by
  intro hK hα hStraighten hInv hirr hP hT
  let hval : IsOpenEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val
  let : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  let : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨c, hc, ε, hε, hsmall, hSmooth⟩ :=
    subgroupNormTraceSmoothing (F := F) K he (Measure.addHaar : Measure A) ν hK hStraighten hInv
  obtain ⟨d, hd, hHaar⟩ := exponentialCongruenceHaar (F := F) (A := S)
  refine ⟨c, hc, ε, hε, d, hd, hsmall,
    fun r hr hr₁ hcr hrε t ht ht₁ htd hrK htK htU => ?_⟩
  let K' := subgroupNormUnit K hr hr₁
  let hK' := isCompact_subgroupNormUnit K hr hr₁ hrK
  let M := normUnitCongruence (R := S) ht.le ht₁
  let ι := subgroupNormSliceHom α K ht ht₁ htK
  have hι := continuous_subgroupNormSliceHom α K ht ht₁ htK
  let hb := isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology UK := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology M := hb.isEmbedding.secondCountableTopology
  let ω := ρ.comap (normUnitCoordinate (A := S) ht.le ht₁)
  obtain ⟨_, _, hM⟩ := hHaar t ht ht₁ htd
  let : ω.IsHaarMeasure := (hM ρ).1
  obtain ⟨Q, hQ, hEval⟩ :=
    subgroupCompactDescentPushforward α K s ν ρ P D T hK hα hP hT K' ht ht₁ htK htU
  let νK := ν.comap (Subtype.val : K' → K)
  let : νK.IsHaarMeasure := IsHaarMeasure.comap (mH := inferInstance) (f := K'.toSubgroup.subtype)
    ν K'.isOpen.isOpenEmbedding_subtypeVal
  let : CompactSpace K' := isCompact_iff_compactSpace.mp hK'
  let f₀ : SchwartzBruhat K' :=
    ⟨fun _ => 1, IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  have hvol : (νK.real univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos νK ⟨1, mem_univ _⟩))
      isCompact_univ.measure_ne_top).ne'
  have hconst : (∫ k : K', f₀ k ∂νK) = (νK.real univ : ℂ) := by
    change (∫ _ : K', (1 : ℂ) ∂νK) = _
    rw [integral_const, Complex.real_smul, mul_one]
  have hD : Distribution.IsConjugationInvariant D := distribution_isConjugationInvariant ν π hπ
  change ∀ (σ : SmoothRep.{0, v, v} ℂ M) [FiniteDimensional ℂ σ],
    T (openEmbeddingTestExtension hb (compactTraceTest σ.representation σ.isSmooth)) ≠ 0 → _
  intro σ hσ hNZ
  let g := compactTraceTest σ.representation σ.isSmooth
  let f := compactSliceTraceTest K' hK' σ.representation σ.isSmooth
  have hF : D (Q f) ≠ 0 := by
    change D (Q (SchwartzBruhat.tensor f₀ g)) ≠ 0
    have h := hEval f₀ g
    change D (Q (SchwartzBruhat.tensor f₀ g)) =
      (∫ k : K', f₀ k ∂νK) * T (openEmbeddingTestExtension hb g) at h
    rw [h, hconst]
    exact mul_ne_zero hvol hNZ
  obtain ⟨_, _, _, I, S₀, z, O, τ, hFD, a, _, hOrbit, hChar, hFixed⟩ :=
    hSmooth r hr hr₁ hcr hrε hrK (Q f)
  let : ∀ k, FiniteDimensional ℂ (τ k) := hFD
  obtain ⟨j₀, hj₀, hInter, m, hm⟩ := compactTraceDescentWitness_of_finiteSmoothing K' hK' ν ω
    ι hι s Q D σ.representation σ.isSmooth S₀ (fun j₁ => (τ j₁ : Type v))
      (fun j₁ => (τ j₁).representation)
      (fun j₁ => (τ j₁).isSmooth) (fun _ => a) hQ hD hFixed hF
  let τ₀ := (τ j₀).representation
  let hτ₀ := (τ j₀).isSmooth
  let y := s * ι m
  refine ⟨z j₀, O j₀, τ j₀, hFD j₀, hOrbit j₀ hj₀, hChar j₀ hj₀, hInter, m, hm, ?_, ?_⟩
  · exact compactTraceSelfIntertwining K' hK' τ₀ hτ₀ D y hD hm
  · exact fun K₁ hK₁ => compactTypeAdmissibility K₁ K' hK' ν π hπ τ₀ hτ₀ hirr hK₁ y hm

end Witness

end Langlands.BaseChange
