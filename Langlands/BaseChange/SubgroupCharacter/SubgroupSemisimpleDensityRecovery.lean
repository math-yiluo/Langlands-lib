import Langlands.BaseChange.SubgroupCharacter.SubgroupDescendedDensityFromFourier
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.TwistedCharacter.LocalCharacterDensity
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.HarmonicAnalysis.Distribution.PushforwardLocalDensity

/-!
# Character densities at semisimple points of an open subgroup from the descended slice

`subgroupDensityRecovery` transfers a density at zero of the cut-off slice distribution of the
semisimple descent to an open subgroup `K` of the units back to a density of the original
distribution near the semisimple point `s ∈ K`. With the semisimple descent
`subgroupSemisimpleDescent`, `subgroupSemisimpleDensityFromDescent` turns the local density of the
descended character distributions of the open subgroups of finite index of `GL_n(F)` containing
the commutator subgroup into local character densities at the semisimple points of these
subgroups. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis UnitConjugation Set Function
  _root_.Topology

section ProductDensity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
  [LocallyCompactSpace X] [LocallyCompactSpace Y] [SecondCountableTopology X]
  [SecondCountableTopology Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
  (ξ : Measure Y) [SigmaFinite ξ] (θ : Y → ℂ) (hθ : Integrable θ ξ)

include hθ in
omit [T2Space X] [T2Space Y] [SecondCountableTopology Y] [BorelSpace X] [BorelSpace Y] in
/-- An integrable function of the second coordinate is locally integrable for the product of a
measure finite on compact sets with a σ-finite measure. -/
theorem locallyIntegrable_comp_snd_prod_of_integrable :
    LocallyIntegrable (θ ∘ Prod.snd) (μ.prod ξ) := by
  rw [locallyIntegrable_iff]
  intro K hK
  let J := Prod.fst '' K
  have hJ : IsCompact J := hK.image continuous_fst
  have hFin : IsFiniteMeasure (μ.restrict J) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hJ.measure_lt_top⟩
  have h : IntegrableOn (θ ∘ Prod.snd) (J ×ˢ univ) (μ.prod ξ) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hθ.comp_snd (μ.restrict J)
  exact h.mono_set (fun z hz => ⟨⟨z, hz, rfl⟩, trivial⟩)

include hθ in
/-- If `T` has the integrable density `θ` on tests supported in `V`, the tensor product of a
measure `μ` with `T` has the density `θ ∘ Prod.snd` for `μ × ξ` on tests supported in
`X × V`. -/
theorem tensor_ofMeasure_apply_of_localDensity {V : Set Y} (T : Distribution Y)
    (hT : ∀ f : SchwartzBruhat Y, support (f : Y → ℂ) ⊆ V → T f = ∫ y, θ y * f y ∂ξ)
    (f : SchwartzBruhat (X × Y)) (hf : support (f : X × Y → ℂ) ⊆ univ ×ˢ V) :
    Distribution.tensor (Distribution.ofMeasure μ) T f = ∫ z, θ z.2 * f z ∂(μ.prod ξ) := by
  have hI := (locallyIntegrable_comp_snd_prod_of_integrable μ ξ θ hθ
    ).integrable_smul_right_of_hasCompactSupport f.continuous f.hasCompactSupport
  rw [Distribution.tensor_apply, Distribution.ofMeasure_apply,
    integral_prod (fun z => θ z.2 * f z) hI]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    rw [Distribution.partialApplySnd_apply, hT]
    · rfl
    · exact fun y hy => (hf (show (x, y) ∈ support (f : X × Y → ℂ) from hy)).2

end ProductDensity

section Slice

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [TotallyDisconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {U C W : Set Y} (hU : IsOpen U) (hC : IsOpen C) (hW : IsOpen W) {y₀ : Y}
  (hyC : y₀ ∈ C) (hyW : y₀ ∈ W) (ν : Measure Y)
  (T₀ : Distribution Y) (T : Distribution U) (θ : Y → ℂ)
  (hθ : LocallyIntegrableOn θ W ν)
  (hTW : ∀ f : SchwartzBruhat Y, support (f : Y → ℂ) ⊆ W → T₀ f = ∫ y, θ y * f y ∂ν)
  (hTC : ∀ f : SchwartzBruhat U, support (f : U → ℂ) ⊆ Subtype.val ⁻¹' C →
    T₀ (SchwartzBruhat.extendZero hU f) = T f)

include hC hW hyC hyW hθ hTW hTC in
/-- Let `T` be a distribution on an open set `U` agreeing on tests supported in `C` with the
zero extensions to a distribution `T₀`, and let `T₀` have a locally integrable density on `W`.
Then `T` has an integrable density near each point `y₀ ∈ U ∩ C ∩ W`. -/
theorem openSubsetLocalDensity (hyU : y₀ ∈ U) :
    ∃ V : Set U, IsOpen V ∧ (⟨y₀, hyU⟩ : U) ∈ V ∧
      ∃ ρ : U → ℂ, Integrable ρ (ν.comap Subtype.val) ∧
        ∀ f : SchwartzBruhat U, support (f : U → ℂ) ⊆ V →
          T f = ∫ z, ρ z * f z ∂(ν.comap Subtype.val) := by
  obtain ⟨K, hKc, hK, hyK, hKsub⟩ := exists_compact_clopen ((hC.inter hW).mem_nhds ⟨hyC, hyW⟩)
  let η := K.indicator θ
  have hη : Integrable η ν := (integrable_indicator_iff hK.2.measurableSet).2
    (hθ.integrableOn_compact_subset (hKsub.trans inter_subset_right) hKc)
  let ι : U → Y := Subtype.val
  let he := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hρη : Integrable (η ∘ ι) (ν.comap ι) := by
    apply he.integrable_map_iff.mp
    rw [he.map_comap]
    exact hη.mono_measure Measure.restrict_le_self
  refine ⟨ι ⁻¹' K, hK.2.preimage continuous_subtype_val, hyK, η ∘ ι, hρη, fun f hf => ?_⟩
  let g := SchwartzBruhat.extendZero hU f
  have hg (y : support (g : Y → ℂ)) : y.val ∈ K := by
    have hyU : y.val ∈ U := SchwartzBruhat.support_extendZero_subset hU f y.property
    exact hf (show f ⟨y.val, hyU⟩ ≠ 0 from fun h =>
      y.property ((SchwartzBruhat.extendZero_apply_of_mem hU f hyU).trans h))
  have hPg : support (g : Y → ℂ) ⊆ W := fun y hy => (hKsub (hg ⟨y, hy⟩)).2
  have hRC : support (f : U → ℂ) ⊆ Subtype.val ⁻¹' C := fun z hz => (hKsub (hf hz)).1
  rw [← hTC f hRC, hTW g hPg]
  calc
    _ = ∫ y, η y * g y ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        by_cases hy : g y = 0
        · simp [hy]
        · change θ y * g y = K.indicator θ y * g y
          rw [indicator_of_mem (hg ⟨y, hy⟩)]
    _ = ∫ y in range ι, η y * g y ∂ν := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hyU : y ∉ U := fun h => hy ⟨⟨y, h⟩, rfl⟩
      simp [g, SchwartzBruhat.extendZero_apply_of_not_mem hU f hyU]
    _ = _ := by
      rw [← he.map_comap, he.integral_map]
      simp only [g, ι, comp_apply, SchwartzBruhat.extendZero_apply_subtype]

end Slice

section Recovery

variable {F R : Type*} [NontriviallyNormedField F] [ProperSpace F]
  [NormedRing R] [NormedAlgebra F R] [CompleteSpace R] [FiniteDimensional F R]
  (α : R ≃ₐ[F] R) (K : Subgroup Rˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "UK" => subgroupConjugationDomain α K

omit [CompleteSpace R] in
/-- The subgroup descent map sends the identity conjugator and the zero slice point to `s`. -/
theorem subgroupSliceConjugation_one_zero (h0 : (0 : S) ∈ UK) :
    subgroupSliceConjugation α K s (1, ⟨0, h0⟩) = s := by
  apply Subtype.ext
  apply Units.ext
  change ((1 : Rˣ) * ((s : Rˣ) * adjointSliceUnit α ⟨0, h0.fst⟩) * (1 : Rˣ)⁻¹ : Rˣ).val = _
  simp [adjointSliceUnit_val]

variable [TotallyDisconnectedSpace R] [SecondCountableTopology R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]
  [MeasurableSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)]

/-- **Recovery of a density at a semisimple point of an open subgroup.** Let `K` be an open
subgroup of `Rˣ`, `s ∈ K`, `ν` a measure on `K` and `ρ` an additive Haar measure on `S`. Let `P`
be a test pushforward for `ν × ρ` along the descent map `(g, y) ↦ g s (1 + y) g⁻¹` from `K` times
the slice domain to `K`, and let the pullback `D ∘ P` of a distribution `D` on `K` be `ν`
tensored with a distribution `T` on the slice domain. If a distribution `T₀` on `S` agrees with
`T` on tests supported in an open neighborhood `C ⊆ UK` of zero and has a locally integrable
density on an open neighborhood `W` of zero, then `D` has an integrable density for `ν` on an
open neighborhood of `s`. -/
def SubgroupDensityRecoveryStatement [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [SecondCountableTopology K] (ν : Measure K)
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SigmaFinite ν] (ρ : Measure S)
    [ρ.IsAddHaarMeasure] (D : Distribution K) : Prop :=
  have := ‹BorelSpace (adjointFixedAlgebra α)›;
  have := ‹SecondCountableTopology R›;
  have := ‹TotallyDisconnectedSpace R›;
  ∀ hK : IsOpen (K : Set Rˣ),
  ∀ (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    (T₀ : Distribution S) (C W : Set S),
    SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap Subtype.val)) ν
      (subgroupSliceConjugation α K s) P →
    D.comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
    IsOpen C → 0 ∈ C → C ⊆ UK →
    (∀ f : SchwartzBruhat UK, support (f : UK → ℂ) ⊆ Subtype.val ⁻¹' C →
      T₀ (SchwartzBruhat.extendZero (isOpen_subgroupConjugationDomain α K hK) f) = T f) →
    IsOpen W → 0 ∈ W →
    (∃ θ : S → ℂ, LocallyIntegrableOn θ W ρ ∧ ∀ f : SchwartzBruhat S,
      support (f : S → ℂ) ⊆ W → T₀ f = ∫ y, θ y * f y ∂ρ) →
    ∃ A : Set K, IsOpen A ∧ s ∈ A ∧ ∃ η : K → ℂ, Integrable η ν ∧
      ∀ f : SchwartzBruhat K, support (f : K → ℂ) ⊆ A → D f = ∫ x, η x * f x ∂ν

/-- The density of `T₀` near zero restricts to a density of `T` near the zero slice point; its
pullback to `K` times the slice domain is a density of the tensor product `D ∘ P`, and
`pushforwardLocalDensity` carries it to a density of `D` near the image `s` of the identity
conjugator and the zero slice point. -/
theorem subgroupDensityRecovery [T2Space K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] [SecondCountableTopology K] (ν : Measure K)
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SigmaFinite ν] (ρ : Measure S)
    [ρ.IsAddHaarMeasure] (D : Distribution K) :
    SubgroupDensityRecoveryStatement α K s ν ρ D := by
  rintro hK P T T₀ C W hP hT hC hzero hCU hTC hW hzeroW ⟨θ, hθ, hTW⟩
  have hUK := isOpen_subgroupConjugationDomain α K hK
  let : ProperSpace S := FiniteDimensional.proper F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology UK := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace UK := hUK.locallyCompactSpace
  let ξ := ρ.comap (Subtype.val : UK → S)
  let : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ρ continuous_subtype_val
    hUK.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : ξ.IsOpenPosMeasure := IsOpenPosMeasure.comap ρ hUK.isOpenEmbedding_subtypeVal
  let y₀ : UK := ⟨0, hCU hzero⟩
  obtain ⟨V, hV, hy₀V, θ', hθ', hT'⟩ := openSubsetLocalDensity hUK hC hW hzero hzeroW ρ T₀ T θ
    hθ hTW hTC y₀.property
  have hq : Continuous (subgroupSliceConjugation α K s) :=
    continuous_subgroupSliceConjugation α K s
  obtain ⟨A, hA, hsA, η, hη, hident⟩ := pushforwardLocalDensity (P := P) D
    (univ ×ˢ V) (1, y₀) hq hP (isOpen_univ.prod hV) ⟨trivial, hy₀V⟩
    ⟨θ' ∘ Prod.snd, (locallyIntegrableOn_univ.2
        (locallyIntegrable_comp_snd_prod_of_integrable ν ξ θ' hθ')).mono_set (subset_univ _),
      fun f hf => by
        change (D.comp P) f = _
        rw [hT]
        exact tensor_ofMeasure_apply_of_localDensity ν ξ θ' hθ' T hT' f hf⟩
  rw [subgroupSliceConjugation_one_zero α K s y₀.property] at hsA
  exact ⟨A, hA, hsA, η, hη, hident⟩

end Recovery

section Borel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ}

/-- `isCharacterDensityOn_of_oneHaar` for a Haar measure on any Borel measurable structure of
`G`. -/
theorem isCharacterDensityOn_of_borelHaar {Θ : G → ℂ} {U : Set G} [m : MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (hli : LocallyIntegrableOn Θ U μ)
    (htr : ∀ f : SchwartzBruhat G, support (f : G → ℂ) ⊆ U →
      Character.distribution μ ρ hρ f = ∫ x, f x * Θ x ∂μ) :
    IsCharacterDensityOn ρ hρ Θ U := by
  obtain rfl : m = borel G := BorelSpace.measurable_eq
  exact isCharacterDensityOn_of_oneHaar μ hli htr

end Borel

section GeneralLinear

/-- Local character densities at the semisimple points of the open subgroups of finite index of
`GL_n(F)` containing the commutator subgroup. Here `s ∈ K` is semisimple when conjugation by `s`
is a semisimple operator on the matrix algebra. -/
def SubgroupGLSemisimpleLocalDensityStatement.{u, w} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    let G := GeneralLinear n F
    ∀ (K : Subgroup G) (hK : IsOpen (K : Set G)), K.FiniteIndex → commutator G ≤ K →
    haveI : LocallyCompactSpace K := hK.locallyCompactSpace
    ∀ {W : Type w} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ K W) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ s : K, Module.End.IsSemisimple (unitConjugationAlgEquiv (F := F) (s : G)).toLinearMap →
        ∃ A : Set K, IsOpen A ∧ s ∈ A ∧ ∃ Θ : K → ℂ, IsCharacterDensityOn π hπ Θ A

/-- The local density of the descended character distributions at zero gives local character
densities at the semisimple points. -/
def SubgroupSemisimpleDensityFromDescentStatement.{u, w} : Prop :=
  SubgroupGLDescendedLocalDensityStatement.{u, w} → SubgroupGLSemisimpleLocalDensityStatement.{u, w}

set_option maxHeartbeats 1600000 in
/-- Descend the character distribution at `s` with `subgroupSemisimpleDescent` for a Haar measure
of `GL_n(F)` restricted to `K`, take the density at zero of the cut-off slice distribution from
the hypothesis, and recover a density near `s` with `subgroupDensityRecovery`. -/
theorem subgroupSemisimpleDensityFromDescent.{u, w} :
    SubgroupSemisimpleDensityFromDescentStatement.{u, w} := by
  intro hDensity F _ _ _ _ _ n G
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let Mat := Matrix (Fin n) (Fin n) F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  let : SecondCountableTopology G := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro K hK hKi hKc
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  let : SecondCountableTopology K := IsEmbedding.subtypeVal.secondCountableTopology
  intro W _ _ π hπ hirr s hss
  let α : Mat ≃ₐ[F] Mat := unitConjugationAlgEquiv (F := F) (s : G)
  have hαs : ∀ x : Mat, α x = conjugationHomeomorph (s : G) x := fun _ => rfl
  have hα : ∀ g : G, Units.map α.toMonoidHom g = (s : G) * g * (s : G)⁻¹ :=
    fun _ => Units.ext rfl
  have hα' : Module.End.IsSemisimple α.toLinearMap := hss
  let S := adjointFixedAlgebra α
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let : ProperSpace S := FiniteDimensional.proper F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let μ : Measure G := Measure.haar
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μ.InnerRegular := inferInstance
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  let ν := μ.comap ((↑) : K → G)
  let : ν.IsHaarMeasure :=
    IsHaarMeasure.comap (mH := inferInstance) μ (f := K.subtype) hK.isOpenEmbedding_subtypeVal
  let : ν.IsMulRightInvariant :=
    IsMulRightInvariant.comap μ (f := K.subtype) hK.isOpenEmbedding_subtypeVal.measurableEmbedding
  let ρ : AdditiveHaarMeasure S := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let D := Character.distribution ν π hπ
  have hD : Distribution.IsConjugationInvariant D :=
    Character.distribution_isConjugationInvariant ν π hπ
  let B := adjointFixedTracePairing α
  have hB : IsInvariantPairing B :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hα',
      adjointFixedTracePairing_conjugation α⟩
  have hval : IsOpenEmbedding (Units.val : G → Mat) := Units.isOpenEmbedding_val
  obtain ⟨P, T, T₀, C, hC, hzero, hCU, hP, hT, hT₀, hsupp, hagree⟩ :=
    subgroupSemisimpleDescent α K s μ ρ.measure hval D hK hα hα' hD
      (pairingHaarPreservation B ρ.measure hB)
  obtain ⟨V, hV, hVzero, hDensityT₀⟩ :=
    hDensity F n K hK hKi hKc π hπ hirr s α hαs hα' ν ρ P T T₀ C hC hzero hCU hP hT
      (fun u hu => hT₀ u hu) hsupp hagree
  obtain ⟨A, hA, hsA, η, hη, hident⟩ := subgroupDensityRecovery α K s ν ρ.measure D hK
    P T T₀ C V hP hT hC.isOpen hzero hCU hagree hV hVzero hDensityT₀
  refine ⟨A, hA, hsA, η, ?_⟩
  refine isCharacterDensityOn_of_borelHaar ν ((hη.integrableOn (s := A)).locallyIntegrableOn) ?_
  intro f hf
  simpa only [mul_comm] using hident f hf

end GeneralLinear

end Langlands.BaseChange
