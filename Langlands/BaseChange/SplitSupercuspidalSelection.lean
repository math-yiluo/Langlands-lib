import Langlands.Representation.AffineGeneric.SelectionTest
import Langlands.Representation.Hecke.NormalizedIndicator
import Langlands.BaseChange.SplitMatching
import Langlands.BaseChange.CyclicNormLemma
import Langlands.BaseChange.RegularOrbitalProfileExistence
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.BaseChange.CyclicAlgebraTopology
import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.SigmaInducedIntertwiner
import Langlands.BaseChange.TwistedVanDijk.Measures
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.Representation.CompactCoefficient.CompactFormalDegreeHaarScalingProof
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement
import Langlands.BaseChange.SplitTensorCuspForm

/-!
# A supercuspidal test function at a split place

At a place where a cyclic extension splits completely, the local algebra is `F^{l+1}` with the
cyclic shift `σ`. The module proves `SplitSupercuspidalTestStatement`. It gives a test function
`φ = f ⊗ e ⊗ ⋯ ⊗ e` on `GL_n(F^{l+1})`, with `f` the supercuspidal selection test of `GL_n(F)`
and `e` a normalized indicator of a compact open subgroup. A nonzero twisted trace
`tr(Π(φ) ∘ A)` forces every tensor factor of `Π` to be supercuspidal. The σ-orbital integrals of
`φ` vanish off the σ-elliptic set and are nonzero on a nonempty open set of σ-elliptic elements.
See the paired Markdown.
-/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open ValuativeRel Matrix Langlands.LevelZero GeneralLinear Langlands.HarmonicAnalysis
  Langlands.AffineGeneric

universe u v uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Selection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}
  [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (valuation F) ϖ)
  (ψ : AddChar (Residue F) ℂ)

include hϖ in
/-- An irreducible admissible representation whose integrated action at the test function
`1_{I⁺} · ψ(λ_r)` is nonzero is supercuspidal (for a uniformizer `ϖ`, nontrivial `ψ` and all
`rᵢ ≠ 0`). -/
theorem isSupercuspidal_of_integratedAction_affineGenericTest_ne_zero (hψ : ψ ≠ 1)
    (r : Fin (m + 1) → Residue F) (hr : ∀ i, r i ≠ 0)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F) W) (hπ : IsAdmissible π)
    (hirr : π.IsIrreducible) (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (hne : Hecke.integratedAction μ π hπ.1 (affineGenericTest ϖ ψ r) ≠ 0) :
    GeneralLinear.IsSupercuspidal π := by
  let φ := affineGenericTest ϖ ψ r
  let T := Hecke.integratedAction μ π hπ.1
  obtain ⟨w, hw⟩ : ∃ w, T φ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (LinearMap.ext h)
  set v := T φ w with hv
  have heig : ∀ z ∈ iwahoriRadical m, π z v = ψ (affineForm ϖ r z⁻¹) • v := by
    intro z hz
    rw [hv, ← Hecke.integratedAction_leftTranslate μ π hπ.1 z φ w,
      leftTranslate_affineGenericTest hϖ ψ r hz, map_smul, LinearMap.smul_apply]
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (DFunLike.ext _ _ fun s => by rw [h s, AddChar.one_apply])
  refine ⟨hπ, fun B hB g => ?_⟩
  let N := B.conjugateUnipotent g
  refine coinvariants_subsingleton_of_span π N _ (span_range_orbit_eq_top hirr hw) ?_
  rintro _ ⟨h, rfl⟩
  obtain ⟨u0, hu0, hz, hlam⟩ := exists_unipotent_affineForm_eq hϖ r hr t (h⁻¹ * g) B
    (two_le_length_of_parabolic_ne_top B hB)
  set z := h⁻¹ * g * u0 * (h⁻¹ * g)⁻¹ with hzdef
  have hn : (g * u0 * g⁻¹)⁻¹ ∈ N := by
    refine N.inv_mem ⟨u0, hu0, ?_⟩
    rfl
  have hact : π (g * u0 * g⁻¹)⁻¹ (π h v) = ψ t • π h v := by
    have he : (g * u0 * g⁻¹)⁻¹ * h = h * z⁻¹ := by
      rw [hzdef]
      group
    rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply,
      heig z⁻¹ (inv_mem hz), inv_inv, hlam, map_smul]
  rw [SetLike.mem_coe, ← Jacquet.mk_eq_zero]
  have hmk := Jacquet.mk_apply_subgroup π N ⟨_, hn⟩ (π h v)
  change Jacquet.mk π N (π (g * u0 * g⁻¹)⁻¹ (π h v)) = _ at hmk
  rw [hact, map_smul] at hmk
  have h0 : (ψ t - 1) • Jacquet.mk π N (π h v) = 0 := by
    rw [sub_smul, one_smul, hmk, sub_self]
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht)

include hϖ in
/-- An irreducible admissible representation whose integrated action at the averaged selection
test is nonzero is supercuspidal. -/
theorem isSupercuspidal_of_integratedAction_selectionTest_ne_zero
    [Fintype (Residue F)] [DecidableEq (Residue F)] (A : Residue F) (hψ : ψ ≠ 1)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F) W) (hπ : IsAdmissible π)
    (hirr : π.IsIrreducible) (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (hne : Hecke.integratedAction μ π hπ.1 (selectionTest ϖ ψ A) ≠ 0) :
    GeneralLinear.IsSupercuspidal π := by
  unfold selectionTest at hne
  rw [map_smul, map_sum] at hne
  obtain ⟨r, hr, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hne)
  exact isSupercuspidal_of_integratedAction_affineGenericTest_ne_zero hϖ ψ hψ r
    (ne_zero_of_mem_normOneTuples hr) π hπ hirr μ hne'

end Selection

section Convolution

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- The convolution product of copies of a convolution idempotent `e` is `e`. -/
theorem convolutionProduct_const_of_idempotent (e : SchwartzBruhat G)
    (he : Hecke.TestFunction.convolution μ e e = e) (l : ℕ) :
    convolutionProduct μ (fun _ : Fin (l + 1) => e) = e := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [convolutionProduct_succ]
    change Hecke.TestFunction.convolution μ e (convolutionProduct μ (fun _ : Fin (l + 1) => e)) = e
    rw [ih, he]

/-- If `e` is a convolution idempotent with `f * e = f`, the convolution product of `f` followed
by `l` copies of `e` is `f`. -/
theorem convolutionProduct_cons_of_idempotent (f e : SchwartzBruhat G)
    (he : Hecke.TestFunction.convolution μ e e = e)
    (hfe : Hecke.TestFunction.convolution μ f e = f) (l : ℕ) :
    convolutionProduct μ (Fin.cons f (fun _ : Fin l => e)) = f := by
  cases l with
  | zero => rfl
  | succ l =>
    rw [convolutionProduct_succ]
    change Hecke.TestFunction.convolution μ f (convolutionProduct μ (fun _ : Fin (l + 1) => e)) = f
    rw [convolutionProduct_const_of_idempotent μ e he, hfe]

end Convolution

section SplitNorm

variable {F : Type u} [Field F] [TopologicalSpace F] {n l : ℕ}

/-- In the split algebra `F^{l+1}` with the cyclic shift, `δ` is associated with the ordered
product `δ₀ δ₁ ⋯ δ_l` of its coordinates. -/
theorem isNormAssociated_splitCyclicShift_prod (δ : GeneralLinear n (Fin (l + 1) → F)) :
    IsNormAssociated (splitCyclicShift F (l + 1)) (l + 1) δ
      (List.ofFn (splitGLCoordinates F n (l + 1) δ)).prod := by
  obtain ⟨γ, a, ha⟩ := (cyclicNormLemma F (Fin (l + 1) → F) (splitCyclicShift F (l + 1)) (l + 1) n
    (isCyclicAlgebra_splitCyclicShift F l)).1 δ
  have hγ := splitAssociatedNorm_coordinate δ γ a ha
  have h := IsNormAssociated.twistedConj (isCyclicAlgebra_splitCyclicShift F l).pow_eq_one
    ⟨a, ha⟩ 1 (splitGLCoordinates F n (l + 1) a 0)⁻¹
  simp only [inv_one, one_mul, map_one, mul_one, inv_inv] at h
  convert h using 1
  rw [← hγ]
  group

end SplitNorm

section Scaling

open Langlands.QuotientIntegration Langlands.TraceFormula

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [SecondCountableTopology F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E] [Module.Finite F E] {σ : E ≃ₐ[F] E} {n : ℕ}
  [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

/-- Nonvanishing of a σ-orbital integral at `δ` does not depend on the compatible measures, even
when the ambient measure is rescaled by a nonzero factor. -/
theorem sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible_smul
    {μ μ' : Measure (GeneralLinear n E)} {a : NNReal} (ha0 : a ≠ 0) (ha : μ' = a • μ)
    {δ : GeneralLinear n E}
    (μ₁ μ₂ : Measure (sigmaCentralizer σ n δ)) [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant]
    [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    {ν₁ ν₂ : Measure (LeftQuotient (sigmaCentralizer σ n δ))}
    (h₁ : IsCompatible (sigmaCentralizer σ n δ) μ μ₁ ν₁)
    (h₂ : IsCompatible (sigmaCentralizer σ n δ) μ' μ₂ ν₂) (f : GeneralLinear n E → ℂ) :
    sigmaOrbitalIntegral σ n δ ν₁ f ≠ 0 ↔ sigmaOrbitalIntegral σ n δ ν₂ f ≠ 0 := by
  have : SecondCountableTopology (GeneralLinear n E) :=
    generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := E) n
  have hC : IsClosed (sigmaCentralizer σ n δ : Set (GeneralLinear n E)) :=
    isClosed_twistedCentralizer (entrywiseAut σ n) (continuous_entrywiseAut σ n) _
  have : LocallyCompactSpace (sigmaCentralizer σ n δ) := hC.locallyCompactSpace
  have : SecondCountableTopology (sigmaCentralizer σ n δ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨b, hb0, hbμ⟩ := exists_eq_smul_of_isMulRightInvariant μ₁ μ₂
  have hν : b • ν₂ = a • ν₁ := h₁.smul_eq_smul hC h₂ ha hbμ
  have key : (b : ℝ) • sigmaOrbitalIntegral σ n δ ν₂ f =
      (a : ℝ) • sigmaOrbitalIntegral σ n δ ν₁ f := by
    rw [sigmaOrbitalIntegral, sigmaOrbitalIntegral, ← twistedOrbitalIntegral_smul_measure,
      ← twistedOrbitalIntegral_smul_measure, hν]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  constructor
  · intro hne h0
    rw [h0, smul_zero] at key
    exact hne ((smul_eq_zero.mp key.symm).resolve_left ha')
  · intro hne h0
    rw [h0, smul_zero] at key
    exact hne ((smul_eq_zero.mp key).resolve_left hb')

end Scaling

section SplitConcordance

open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n l : ℕ}

/-- At a split place, the σ-orbital integral of a split tensor `ψ₀ ⊗ ⋯ ⊗ ψ_l` at a σ-regular `δ`,
for any Haar measure on `GL_n(F^{l+1})` and any compatible measures, is nonzero exactly when the
orbital integral of the convolution product `ψ₀ * ⋯ * ψ_l` at an associated regular semisimple
`γ` is nonzero, for some (equivalently any) compatible measures on the side of `γ`. -/
theorem exists_compatible_sigmaOrbitalIntegral_splitTensor_ne_zero_iff
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n (Fin (l + 1) → F))]
    [BorelSpace (GeneralLinear n (Fin (l + 1) → F))]
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μE : Measure (GeneralLinear n (Fin (l + 1) → F))) [μE.IsHaarMeasure]
    (ψ : Fin (l + 1) → SchwartzBruhat (GeneralLinear n F))
    {δ : GeneralLinear n (Fin (l + 1) → F)} (hδ : IsSigmaRegular (splitCyclicShift F (l + 1)) (l + 1) δ)
    {γ : GeneralLinear n F} (hδγ : IsNormAssociated (splitCyclicShift F (l + 1)) (l + 1) δ γ)
    (hγ : IsRegularSemisimple γ)
    (μδ : Measure (sigmaCentralizer (splitCyclicShift F (l + 1)) n δ)) [μδ.IsHaarMeasure]
    [μδ.IsMulRightInvariant]
    (νδ : Measure (LeftQuotient (sigmaCentralizer (splitCyclicShift F (l + 1)) n δ)))
    (hc : IsCompatible (sigmaCentralizer (splitCyclicShift F (l + 1)) n δ) μE μδ νδ) :
    ∃ (μγ : Measure (glCentralizer γ)) (_ : μγ.IsHaarMeasure) (_ : μγ.IsMulRightInvariant)
      (νγ : Measure (LeftQuotient (glCentralizer γ))),
      IsCompatible (glCentralizer γ) μF μγ νγ ∧
      (sigmaOrbitalIntegral (splitCyclicShift F (l + 1)) n δ νδ
          (splitTensor fun i => (ψ i : GeneralLinear n F → ℂ)) ≠ 0 ↔
        orbitalIntegral γ νγ (convolutionProduct μF ψ : GeneralLinear n F → ℂ) ≠ 0) := by
  obtain rfl : ‹MeasurableSpace (GeneralLinear n F)› = borel _ := BorelSpace.measurable_eq
  obtain rfl : ‹MeasurableSpace (GeneralLinear n (Fin (l + 1) → F))› = borel _ :=
    BorelSpace.measurable_eq
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear n (Fin (l + 1) → F)) := borel _
  have _ : BorelSpace (GeneralLinear n (Fin (l + 1) → F)) := ⟨rfl⟩
  let σ := splitCyclicShift F (l + 1)
  have hcyc : IsCyclicAlgebra σ (l + 1) := isCyclicAlgebra_splitCyclicShift F l
  let μ₀ : Measure (GeneralLinear n (Fin (l + 1) → F)) := splitProductMeasure μF
  have : μ₀.IsHaarMeasure := splitProductMeasure_isHaar μF
  have hsplit : IsSplitProductHaar μF μ₀ := splitProductMeasure_isSplitProductHaar μF
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  obtain ⟨mF, mE, pF, pE, dF, dE, -, hassoc⟩ :=
    regularOrbitalProfileExistence F (Fin (l + 1) → F) σ (l + 1) n hcyc μF μ₀
  let r : {δ : GeneralLinear n (Fin (l + 1) → F) // IsSigmaRegular σ (l + 1) δ} := ⟨δ, hδ⟩
  let s : {γ : GeneralLinear n F // IsRegularSemisimple γ} := ⟨γ, hγ⟩
  let μr : Measure (sigmaCentralizer σ n δ) := mE.centralizer r
  let νr : Measure (LeftQuotient (sigmaCentralizer σ n δ)) := mE.quotient r
  have : μr.IsHaarMeasure := mE.haar r
  have : μr.IsMulRightInvariant := mE.rightInvariant r
  have hcr : IsCompatible (sigmaCentralizer σ n δ) μ₀ μr νr := mE.compatible r
  let μs : Measure (glCentralizer γ) := mF.centralizer s
  let νs : Measure (LeftQuotient (glCentralizer γ)) := mF.quotient s
  have : μs.IsHaarMeasure := mF.haar s
  have : μs.IsMulRightInvariant := mF.rightInvariant s
  have hcs : IsCompatible (glCentralizer γ) μF μs νs := mF.compatible s
  have hconc := ((splitMatching F n l μF).2 μ₀ inferInstance hsplit ψ).2 δ γ hδγ hγ
  have heq := hconc μr μs νr νs hcr hcs (hassoc r s hδγ)
  refine ⟨μs, inferInstance, inferInstance, νs, hcs, ?_⟩
  rw [← heq]
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  have := generalLinear_t2Space_of_finite F (Fin (l + 1) → F) n
  have := generalLinear_locallyCompactSpace_of_finite F (Fin (l + 1) → F) n
  have := generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := Fin (l + 1) → F) n
  have hμ := Measure.isMulLeftInvariant_eq_smul μE μ₀
  exact (sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible_smul (F := F)
    (Measure.haarScalarFactor_pos_of_isHaarMeasure μE μ₀).ne' hμ μr μδ hcr hc _).symm

/-- At a split place, if the convolution product of `ψ₀, …, ψ_l` has vanishing constant terms, the
σ-orbital integrals of the split tensor `ψ₀ ⊗ ⋯ ⊗ ψ_l` vanish off the σ-elliptic set, for every
Haar measure on `GL_n(F^{l+1})`. -/
theorem sigmaOrbitalIntegralsVanishOffElliptic_splitTensor (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n (Fin (l + 1) → F))]
    [BorelSpace (GeneralLinear n (Fin (l + 1) → F))]
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μE : Measure (GeneralLinear n (Fin (l + 1) → F))) [μE.IsHaarMeasure]
    (ψ : Fin (l + 1) → SchwartzBruhat (GeneralLinear n F))
    (hψ : HasVanishingConstantTerms (convolutionProduct μF ψ : GeneralLinear n F → ℂ)) :
    SigmaOrbitalIntegralsVanishOffElliptic (splitCyclicShift F (l + 1)) (l + 1) μE
      (splitTensor fun i => (ψ i : GeneralLinear n F → ℂ)) := by
  intro δ hδ hne μδ _ _ νδ hc
  obtain ⟨γ, hδγ, hγ⟩ := hδ
  obtain ⟨μγ, _, _, νγ, hcγ, hiff⟩ :=
    exists_compatible_sigmaOrbitalIntegral_splitTensor_ne_zero_iff μF μE ψ ⟨γ, hδγ, hγ⟩ hδγ hγ
      μδ νδ hc
  by_contra h
  apply hiff.mp h
  obtain rfl : ‹MeasurableSpace (GeneralLinear n F)› = borel _ := BorelSpace.measurable_eq
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  exact cuspFormOrbitalVanishing F n hn μF (convolutionProduct μF ψ) hψ γ hγ
    (fun he => hne ⟨γ, hδγ, he⟩) μγ νγ hcγ

/-- At a split place, let `S ⊆ GL_n(F)` consist of regular elliptic elements at which the orbital
integrals of the convolution product `ψ₀ * ⋯ * ψ_l` are nonzero for all compatible measures. Then
every `δ ∈ GL_n(F^{l+1})` whose ordered coordinate product `δ₀ δ₁ ⋯ δ_l` lies in `S` is σ-elliptic
and the σ-orbital integrals of `ψ₀ ⊗ ⋯ ⊗ ψ_l` at `δ` are nonzero for all compatible measures. -/
theorem sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n (Fin (l + 1) → F))]
    [BorelSpace (GeneralLinear n (Fin (l + 1) → F))]
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μE : Measure (GeneralLinear n (Fin (l + 1) → F))) [μE.IsHaarMeasure]
    (ψ : Fin (l + 1) → SchwartzBruhat (GeneralLinear n F)) (S : Set (GeneralLinear n F))
    (hS : ∀ γ ∈ S, IsRegularElliptic γ ∧
      ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
        (νγ : Measure (LeftQuotient (glCentralizer γ))),
        IsCompatible (glCentralizer γ) μF μγ νγ →
          orbitalIntegral γ νγ (convolutionProduct μF ψ : GeneralLinear n F → ℂ) ≠ 0)
    (δ : GeneralLinear n (Fin (l + 1) → F))
    (hδ : (List.ofFn (splitGLCoordinates F n (l + 1) δ)).prod ∈ S) :
    IsSigmaElliptic (splitCyclicShift F (l + 1)) (l + 1) δ ∧
      ∀ (μδ : Measure (sigmaCentralizer (splitCyclicShift F (l + 1)) n δ)) [μδ.IsHaarMeasure]
        [μδ.IsMulRightInvariant]
        (νδ : Measure (LeftQuotient (sigmaCentralizer (splitCyclicShift F (l + 1)) n δ))),
        IsCompatible (sigmaCentralizer (splitCyclicShift F (l + 1)) n δ) μE μδ νδ →
          sigmaOrbitalIntegral (splitCyclicShift F (l + 1)) n δ νδ
            (splitTensor fun i => (ψ i : GeneralLinear n F → ℂ)) ≠ 0 := by
  have hδγ := isNormAssociated_splitCyclicShift_prod δ
  obtain ⟨hell, hne⟩ := hS _ hδ
  refine ⟨⟨_, hδγ, hell⟩, fun μδ _ _ νδ hc => ?_⟩
  obtain ⟨μγ, _, _, νγ, hcγ, hiff⟩ :=
    exists_compatible_sigmaOrbitalIntegral_splitTensor_ne_zero_iff μF μE ψ
      ⟨_, hδγ, hell.isRegularSemisimple⟩ hδγ hell.isRegularSemisimple μδ νδ hc
  exact hiff.mpr (hne μγ νγ hcγ)

end SplitConcordance

section Shift

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  [IsModuleTopology F E]

/-- The entrywise action `g ↦ g^σ` of `σ` as a topological group automorphism of `GL_n(E)`. -/
def entrywiseContinuousMulEquiv (σ : E ≃ₐ[F] E) (n : ℕ) :
    GeneralLinear n E ≃ₜ* GeneralLinear n E :=
  { entrywiseAut σ n with
    continuous_toFun := by
      change Continuous (fun g : GeneralLinear n E => entrywiseAut σ n g)
      exact continuous_entrywiseAut σ n
    continuous_invFun := by
      change Continuous (fun g : GeneralLinear n E => entrywiseAut σ.symm n g)
      exact continuous_entrywiseAut σ.symm n }

@[simp] theorem entrywiseContinuousMulEquiv_apply (σ : E ≃ₐ[F] E) (n : ℕ)
    (g : GeneralLinear n E) : entrywiseContinuousMulEquiv σ n g = entrywiseAut σ n g := rfl

variable {n : ℕ} [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
  [TotallyDisconnectedSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- If the entrywise action of `σ` preserves the Haar measure `μ`, the twisted trace
`f ↦ tr(Π(f) ∘ A)` of a σ-intertwiner `A` is invariant under `f ↦ f ∘ θ⁻¹`, `θ(g) = g^σ`: since
`A` is an isomorphism of `Π` onto `Π ∘ θ`, `Π(f ∘ θ⁻¹) = A Π(f) A⁻¹`. -/
theorem twistedDistribution_pullback_entrywise_symm (σ : E ≃ₐ[F] E)
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    (hμ : μ.map (entrywiseContinuousMulEquiv σ n) = μ)
    (P : Representation ℂ (GeneralLinear n E) W) (hP : IsAdmissible P)
    (A : SigmaIntertwiner σ n P) (f : SchwartzBruhat (GeneralLinear n E)) :
    twistedDistribution μ P hP A.toLinearMap
        (Hecke.TestFunction.pullback (entrywiseContinuousMulEquiv σ n).symm.toHomeomorph f) =
      twistedDistribution μ P hP A.toLinearMap f := by
  let θ := entrywiseContinuousMulEquiv σ n
  have heP : IsAdmissible (P.comp θ.toMonoidHom) := isAdmissible_comp_continuousMulEquiv P θ hP
  have h1 := twistedDistribution_comp_equiv θ μ P hP heP A.toLinearMap f
  have h2 := twistedDistribution_eq_of_equivalent μ hP heP A A.toLinearMap
  have hconj : A.toLinearEquiv.conj A.toLinearMap = A.toLinearMap := by
    ext v
    change A.toLinearEquiv (A.toLinearEquiv (A.toLinearEquiv.symm v)) = A.toLinearEquiv v
    rw [LinearEquiv.apply_symm_apply]
  rw [hconj] at h2
  have : (μ.map θ).IsHaarMeasure := θ.isHaarMeasure_map μ
  have key : ∀ (ν : Measure (GeneralLinear n E)) [IsFiniteMeasureOnCompacts ν]
      [ν.IsMulLeftInvariant], ν = μ → ∀ g : SchwartzBruhat (GeneralLinear n E),
        twistedDistribution ν P hP A.toLinearMap g = twistedDistribution μ P hP A.toLinearMap g := by
    intro ν _ _ h g
    subst h
    rfl
  rw [← key (μ.map θ) hμ, ← h1, h2]

end Shift

section SplitHaar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n l : ℕ}

/-- Every Haar measure on `GL_n(F^l)` is invariant under the cyclic shift of coordinates. -/
theorem map_entrywiseContinuousMulEquiv_splitCyclicShift
    [MeasurableSpace (GeneralLinear n (Fin l → F))] [BorelSpace (GeneralLinear n (Fin l → F))]
    (μ : Measure (GeneralLinear n (Fin l → F))) [μ.IsHaarMeasure] :
    μ.map (entrywiseContinuousMulEquiv (splitCyclicShift F l) n) = μ := by
  obtain ⟨K, hK, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n Set.univ Filter.univ_mem
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  have := generalLinear_t2Space_of_finite F (Fin l → F) n
  have := generalLinear_locallyCompactSpace_of_finite F (Fin l → F) n
  have := generalLinear_secondCountable_of_finiteAlgebra (F := F) (E := Fin l → F) n
  let κ := splitGLCoordinates F n l
  let C : Set (GeneralLinear n (Fin l → F)) :=
    κ ⁻¹' Set.univ.pi fun _ => (K : Set (GeneralLinear n F))
  refine TwistedVanDijk.map_eq_self_of_preimage_eq μ _ (C := C) ?_ ?_ ⟨1, ?_⟩ ?_
  · exact κ.toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun _ => hK)
  · exact (isOpen_set_pi Set.finite_univ fun _ _ => K.isOpen).preimage κ.continuous
  · intro i _
    simp only [map_one, Pi.one_apply]
    exact K.one_mem
  · ext g
    simp only [C, Set.mem_preimage, Set.mem_univ_pi, entrywiseContinuousMulEquiv_apply]
    constructor
    · intro h i
      have := h ((finRotate l).symm i)
      rwa [show κ (entrywiseAut (splitCyclicShift F l) n g) ((finRotate l).symm i) =
          κ g i by rw [splitGLCoordinates_shift, Equiv.apply_symm_apply]] at this
    · intro h i
      rw [splitGLCoordinates_shift]
      exact h _

end SplitHaar

section Transport

variable {G : Type u} {H : Type v} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  {V : Type uW} [AddCommGroup V] [Module ℂ V]

/-- Change of variables in the integrated action along a topological group isomorphism. -/
theorem integratedAction_comp_continuousMulEquiv (e : G ≃ₜ* H) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts (μ.map e)]
    (ρ : Representation ℂ H V) (hρ : IsSmooth ρ) (heρ : IsSmooth (ρ.comp e.toMonoidHom))
    (f : SchwartzBruhat G) :
    Hecke.integratedAction μ (ρ.comp e.toMonoidHom) heρ f =
      Hecke.integratedAction (μ.map e) ρ hρ (Hecke.TestFunction.pullback e.symm.toHomeomorph f) := by
  have hp : MeasurePreserving e μ (μ.map e) := ⟨e.continuous.measurable, rfl⟩
  ext v
  have heq : (Hecke.actionIntegrand ρ hρ
      (Hecke.TestFunction.pullback e.symm.toHomeomorph f) v).comp e hp.measurable =
      Hecke.actionIntegrand (ρ.comp e.toMonoidHom) heρ f v := by
    ext x
    change f (e.symm (e x)) • ρ (e x) v = f x • ρ (e x) v
    rw [e.symm_apply_apply]
  have hi := AlgebraicIntegral.integral_comp_measurePreserving
    (Hecke.actionIntegrand ρ hρ (Hecke.TestFunction.pullback e.symm.toHomeomorph f) v) e hp
  rw [heq] at hi
  exact hi

end Transport

section SplitTensorAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n l : ℕ}
  {V : Fin l → Type uW} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Let `Π = ρ₀ ⊗ ⋯ ⊗ ρ_{l-1}` be the tensor product representation of `GL_n(F^l)`, read through
the coordinate projections `F^l → F`. If `ρ_j(χ_j) = 0` for one `j`, then
`Π(χ₀ ⊗ ⋯ ⊗ χ_{l-1}) = 0`, for every Haar measure on `GL_n(F^l)`. -/
theorem integratedAction_tensorPullback_splitTensor_eq_zero
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n (Fin l → F))] [BorelSpace (GeneralLinear n (Fin l → F))]
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μ : Measure (GeneralLinear n (Fin l → F))) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i)) (hρ : ∀ i, IsSmooth (ρ i))
    (hP : IsSmooth (TraceFormula.tensorPullbackRepresentation n
      (fun i => Pi.evalRingHom (fun _ : Fin l => F) i) ρ))
    (χ : Fin l → SchwartzBruhat (GeneralLinear n F))
    (hχ : splitTensor (fun i => (χ i : GeneralLinear n F → ℂ)) ∈
      schwartzBruhatSubmodule (GeneralLinear n (Fin l → F)))
    (j : Fin l) (hj : Hecke.integratedAction μF (ρ j) (hρ j) (χ j) = 0) :
    Hecke.integratedAction μ (TraceFormula.tensorPullbackRepresentation n
      (fun i => Pi.evalRingHom (fun _ : Fin l => F) i) ρ) hP ⟨_, hχ⟩ = 0 := by
  classical
  let : T2Space F := LocalFieldTopology.t2Space F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have := LocalFieldTopology.generalLinear_sigmaCompactSpace F n
  let κ := splitGLCoordinates F n l
  let P := TraceFormula.tensorPullbackRepresentation n
      (fun i => Pi.evalRingHom (fun _ : Fin l => F) i) ρ
  have hPeq : P = (FiniteTensor.external ρ).comp κ.toMonoidHom := by
    ext g : 1
    apply PiTensorProduct.ext
    ext v
    simp [P, TraceFormula.tensorPullbackRepresentation, FiniteTensor.external_tprod, κ]
    rfl
  have hsE : IsSmooth (FiniteTensor.external ρ) := FiniteTensor.isSmooth_external ρ hρ
  have hsE' : IsSmooth ((FiniteTensor.external ρ).comp κ.toMonoidHom) := hPeq ▸ hP
  have := κ.isHaarMeasure_map μ
  have hmap := Measure.isMulLeftInvariant_eq_smul (μ.map κ) (Measure.pi fun _ : Fin l => μF)
  have hpull : Hecke.TestFunction.pullback κ.symm.toHomeomorph ⟨_, hχ⟩ =
      SchwartzBruhat.piTensor χ := by
    apply Hecke.TestFunction.ext
    intro h
    change splitTensor (fun i => (χ i : GeneralLinear n F → ℂ)) (κ.symm h) = ∏ i, χ i (h i)
    rw [splitTensor_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← splitGLCoordinates_apply, show splitGLCoordinates F n l (κ.symm h) = h from
      κ.apply_symm_apply h]
  have key : Hecke.integratedAction μ P hP ⟨_, hχ⟩ =
      Hecke.integratedAction (μ.map κ) (FiniteTensor.external ρ) hsE
        (SchwartzBruhat.piTensor χ) := by
    rw [← hpull, ← integratedAction_comp_continuousMulEquiv κ μ _ hsE hsE']
    congr 1
  rw [key]
  apply PiTensorProduct.ext
  ext v
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
  have hscale : ∀ (ν : Measure (Fin l → GeneralLinear n F)) [IsFiniteMeasureOnCompacts ν],
      ν = Measure.haarScalarFactor (μ.map κ) (Measure.pi fun _ : Fin l => μF) •
        Measure.pi (fun _ : Fin l => μF) →
      Hecke.integratedAction ν (FiniteTensor.external ρ) hsE (SchwartzBruhat.piTensor χ)
          (PiTensorProduct.tprod ℂ v) =
        Hecke.integratedAction (Measure.haarScalarFactor (μ.map κ)
            (Measure.pi fun _ : Fin l => μF) • Measure.pi (fun _ : Fin l => μF))
          (FiniteTensor.external ρ) hsE (SchwartzBruhat.piTensor χ)
          (PiTensorProduct.tprod ℂ v) := by
    intro ν _ h
    subst h
    rfl
  rw [hscale (μ.map κ) hmap, Renard.CompactRepresentation.integratedAction_nnreal_smul_measure,
    integratedAction_external_tprod (fun _ => μF) ρ hρ χ v]
  have h0 : Hecke.integratedAction μF (ρ j) (hρ j) (χ j) (v j) = 0 := by rw [hj]; rfl
  rw [(PiTensorProduct.tprod ℂ).map_coord_zero j h0, smul_zero]

end SplitTensorAction

section SplitDetection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n l : ℕ}

/-- The split tensor of `χ`, as a Schwartz–Bruhat function on `GL_n(F^l)`. -/
def splitTensorTest (χ : Fin l → SchwartzBruhat (GeneralLinear n F)) :
    SchwartzBruhat (GeneralLinear n (Fin l → F)) :=
  ⟨splitTensor fun i => (χ i : GeneralLinear n F → ℂ), (splitTensorCuspForm F n l χ).1⟩

@[simp] theorem splitTensorTest_apply (χ : Fin l → SchwartzBruhat (GeneralLinear n F))
    (g : GeneralLinear n (Fin l → F)) :
    splitTensorTest χ g = splitTensor (fun i => (χ i : GeneralLinear n F → ℂ)) g := rfl

/-- Pulling a split tensor back along `g ↦ g^{σ⁻¹}`, for the cyclic shift `σ`, rotates its
factors. -/
theorem pullback_splitTensorTest (χ : Fin l → SchwartzBruhat (GeneralLinear n F)) :
    Hecke.TestFunction.pullback
        (entrywiseContinuousMulEquiv (splitCyclicShift F l) n).symm.toHomeomorph
        (splitTensorTest χ) = splitTensorTest (fun i => χ (finRotate l i)) := by
  apply Hecke.TestFunction.ext
  intro g
  let θ := entrywiseContinuousMulEquiv (splitCyclicShift F l) n
  let κ := splitGLCoordinates F n l
  have hκ (j : Fin l) : κ (θ.symm g) j = κ g ((finRotate l).symm j) := by
    have h := splitGLCoordinates_shift F n l (θ.symm g) ((finRotate l).symm j)
    rw [Equiv.apply_symm_apply] at h
    rw [← h]
    exact congrArg (fun x => κ x ((finRotate l).symm j)) (θ.apply_symm_apply g)
  change splitTensor (fun i => (χ i : GeneralLinear n F → ℂ)) (θ.symm g) =
    splitTensor (fun i => (χ (finRotate l i) : GeneralLinear n F → ℂ)) g
  rw [splitTensor_apply, splitTensor_apply]
  simp only [← splitGLCoordinates_apply]
  change ∏ j, χ j (κ (θ.symm g) j) = ∏ i, χ (finRotate l i) (κ g i)
  rw [Finset.prod_congr rfl fun j _ => by rw [hκ j],
    ← Equiv.prod_comp (finRotate l) (fun j => χ j (κ g ((finRotate l).symm j)))]
  simp only [Equiv.symm_apply_apply]

variable {V : Fin l → Type uW} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- **Detection of the factors at a split place.** Let `Π = ρ₀ ⊗ ⋯ ⊗ ρ_{l-1}` be the tensor
product representation of `GL_n(F^l)`, read through the coordinate projections, `A` an
isomorphism of `Π` onto `Π^σ` for the cyclic shift `σ`, and `χ₀, …, χ_{l-1}` test functions on
`GL_n(F)`. If `tr(Π(χ₀ ⊗ ⋯ ⊗ χ_{l-1}) ∘ A) ≠ 0`, then `ρ_i(χ_j) ≠ 0` for all `i` and `j`. -/
theorem integratedAction_ne_zero_of_twistedDistribution_splitTensorTest_ne_zero
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n (Fin l → F))] [BorelSpace (GeneralLinear n (Fin l → F))]
    [T2Space (GeneralLinear n (Fin l → F))] [LocallyCompactSpace (GeneralLinear n (Fin l → F))]
    [TotallyDisconnectedSpace (GeneralLinear n (Fin l → F))]
    (μF : Measure (GeneralLinear n F)) [μF.IsHaarMeasure]
    (μ : Measure (GeneralLinear n (Fin l → F))) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i)) (hρ : ∀ i, IsSmooth (ρ i))
    (hP : IsAdmissible (TraceFormula.tensorPullbackRepresentation n
      (fun i => Pi.evalRingHom (fun _ : Fin l => F) i) ρ))
    (A : SigmaIntertwiner (splitCyclicShift F l) n (TraceFormula.tensorPullbackRepresentation n
      (fun i => Pi.evalRingHom (fun _ : Fin l => F) i) ρ))
    (χ : Fin l → SchwartzBruhat (GeneralLinear n F))
    (hne : twistedDistribution μ _ hP A.toLinearMap (splitTensorTest χ) ≠ 0) (i j : Fin l) :
    Hecke.integratedAction μF (ρ i) (hρ i) (χ j) ≠ 0 := by
  let P := TraceFormula.tensorPullbackRepresentation n
    (fun i => Pi.evalRingHom (fun _ : Fin l => F) i) ρ
  have hμ := map_entrywiseContinuousMulEquiv_splitCyclicShift (F := F) (n := n) (l := l) μ
  -- Rotating the factors does not change the twisted trace.
  have hrot : ∀ k : ℕ, twistedDistribution μ P hP A.toLinearMap
      (splitTensorTest (fun i => χ ((finRotate l ^ k) i))) =
      twistedDistribution μ P hP A.toLinearMap (splitTensorTest χ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih, ← twistedDistribution_pullback_entrywise_symm (splitCyclicShift F l) μ hμ P hP A
        (splitTensorTest (fun i => χ ((finRotate l ^ k) i))), pullback_splitTensorTest]
      congr 2
  -- Some rotation carries `i` to `j`.
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (finRotate l ^ k) i = j := by
    by_cases hij : i = j
    · exact ⟨0, by simp [hij]⟩
    · have hl : 2 ≤ l := by
        by_contra hl
        push Not at hl
        interval_cases l
        · exact i.elim0
        · exact hij (Subsingleton.elim i j)
      have hsupp := support_finRotate_of_le hl
      have hx : finRotate l i ≠ i := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ i)
      have hy : finRotate l j ≠ j := Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ j)
      exact (isCycle_finRotate_of_le hl).exists_pow_eq hx hy
  intro hzero
  apply hne
  rw [← hrot k]
  have hvan : Hecke.integratedAction μ P hP.1
      (splitTensorTest (fun i => χ ((finRotate l ^ k) i))) = 0 :=
    integratedAction_tensorPullback_splitTensor_eq_zero μF μ ρ hρ hP.1
      (fun i => χ ((finRotate l ^ k) i)) _ i (by rw [hk]; exact hzero)
  rw [twistedDistribution_apply]
  have h : Character.finiteRankIntegratedAction μ P hP
      (splitTensorTest (fun i => χ ((finRotate l ^ k) i))) = 0 := by
    apply Subtype.ext
    exact hvan
  rw [h]
  exact (FiniteRankEnd.trace : _ →ₗ[ℂ] ℂ).map_zero

end SplitDetection

open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands in
/-- **A supercuspidal test function at a split place.** For a nonarchimedean local field `F` of
characteristic zero and `r l : ℕ`, with `n = r + 1`, the split algebra `F^{l+1} = Fin (l + 1) → F`
with the cyclic shift `σ`, and `GL_n(F)`, `GL_n(F^{l+1})` given their Borel σ-algebras, there is a
Schwartz–Bruhat function `φ` on `GL_n(F^{l+1})` such that:

1. `φ` has vanishing constant terms;
2. for all irreducible admissible representations `ρ₀, …, ρ_l` of `GL_n(F)` (spaces in
   `Type uW`), with `Π = ρ₀ ⊗ ⋯ ⊗ ρ_l` the representation of `GL_n(F^{l+1})` through the coordinate
   projections, admissible, every isomorphism `A` of `Π` onto `Π^σ` and every Haar measure `μ`:
   if `tr(Π(φ) ∘ A) ≠ 0`, then every `ρ_i` is supercuspidal;
3. for every Haar measure on `GL_n(F^{l+1})`, the σ-orbital integrals of `φ` vanish at every
   σ-regular element that is not σ-elliptic;
4. there is a nonempty open set `U` of σ-elliptic elements at which the σ-orbital integrals of `φ`
   are nonzero, for every Haar measure on `GL_n(F^{l+1})`, every right-invariant Haar measure on
   the σ-centralizer and every compatible quotient measure. -/
def SplitSupercuspidalTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (r l : ℕ),
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := ⟨rfl⟩
    haveI := generalLinear_t2Space_of_finite F (Fin (l + 1) → F) (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite F (Fin (l + 1) → F) (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F (Fin (l + 1) → F) (r + 1)
    ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) (Fin (l + 1) → F)),
      HasVanishingConstantTerms ⇑φ ∧
      (∀ (V : Fin (l + 1) → Type uW) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
        (ρ : ∀ i, Representation ℂ (GeneralLinear (r + 1) F) (V i)),
        (∀ i, IsAdmissible (ρ i)) → (∀ i, (ρ i).IsIrreducible) →
        ∀ (hP : IsAdmissible (tensorPullbackRepresentation (r + 1)
            (fun i => Pi.evalRingHom (fun _ : Fin (l + 1) => F) i) ρ))
          (A : SigmaIntertwiner (splitCyclicShift F (l + 1)) (r + 1)
            (tensorPullbackRepresentation (r + 1)
              (fun i => Pi.evalRingHom (fun _ : Fin (l + 1) => F) i) ρ))
          (μ : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) [μ.IsHaarMeasure],
          twistedDistribution μ _ hP A.toLinearMap φ ≠ 0 →
            ∀ i, GeneralLinear.IsSupercuspidal (ρ i)) ∧
      (∀ (μ : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) [μ.IsHaarMeasure],
        SigmaOrbitalIntegralsVanishOffElliptic (splitCyclicShift F (l + 1)) (l + 1) μ ⇑φ) ∧
      ∃ U : Set (GeneralLinear (r + 1) (Fin (l + 1) → F)), IsOpen U ∧ U.Nonempty ∧
        ∀ δ ∈ U, IsSigmaElliptic (splitCyclicShift F (l + 1)) (l + 1) δ ∧
          ∀ (μ : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) [μ.IsHaarMeasure]
            (μδ : Measure (sigmaCentralizer (splitCyclicShift F (l + 1)) (r + 1) δ))
            [μδ.IsHaarMeasure] [μδ.IsMulRightInvariant]
            (νδ : Measure (LeftQuotient (sigmaCentralizer (splitCyclicShift F (l + 1)) (r + 1) δ))),
            IsCompatible (sigmaCentralizer (splitCyclicShift F (l + 1)) (r + 1) δ) μ μδ νδ →
              sigmaOrbitalIntegral (splitCyclicShift F (l + 1)) (r + 1) δ νδ ⇑φ ≠ 0

open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands in
/-- Proof of `SplitSupercuspidalTestStatement`: `φ = f ⊗ e ⊗ ⋯ ⊗ e` with `f` the supercuspidal
selection test of `GL_n(F)` and `e` the normalized indicator of a compact open subgroup under
which `f` is right invariant, so that the convolution product `f * e * ⋯ * e` is `f`. -/
theorem splitSupercuspidalTest : SplitSupercuspidalTestStatement.{u, uW} := by
  intro F _ _ _ _ _ r l
  let _ : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := ⟨rfl⟩
  have := generalLinear_t2Space_of_finite F (Fin (l + 1) → F) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite F (Fin (l + 1) → F) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite F (Fin (l + 1) → F) (r + 1)
  have := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r + 1)
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  let := Fintype.ofFinite (Residue F)
  classical
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨A₀, hA₀, hKl⟩ := exists_kloosterman_ne_zero ψ hψ (r + 1)
  let sel : SchwartzBruhat (GeneralLinear (r + 1) F) := selectionTest ϖ ψ A₀
  let μF : Measure (GeneralLinear (r + 1) F) := Measure.haar
  obtain ⟨K, -, hK, hKs⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance
    (GeneralLinear (r + 1) F) {sel} ⊤
  have hsel := hKs sel (Finset.mem_singleton_self sel)
  let e : SchwartzBruhat (GeneralLinear (r + 1) F) :=
    (Hecke.HeckeAlgebra.normalizedIndicator μF K hK : SchwartzBruhat (GeneralLinear (r + 1) F))
  have he : Hecke.TestFunction.convolution μF e e = e :=
    Hecke.HeckeAlgebra.normalizedIndicator_idempotent μF K hK
  have hse : Hecke.TestFunction.convolution μF sel e = sel :=
    Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μF K hK
      (sel : Hecke.HeckeAlgebra μF) (fun k x => hsel.2 k x)
  let χ : Fin (l + 1) → SchwartzBruhat (GeneralLinear (r + 1) F) := Fin.cons sel fun _ => e
  have hconv : convolutionProduct μF χ = sel :=
    convolutionProduct_cons_of_idempotent μF sel e he hse l
  have hvan : HasVanishingConstantTerms ⇑sel := hasVanishingConstantTerms_selectionTest hϖ hψ
  refine ⟨splitTensorTest χ, (splitTensorCuspForm F (r + 1) (l + 1) χ).2 0 hvan, ?_, ?_, ?_⟩
  · intro V _ _ ρ hadm hirr hP A μ _ hne i
    have h := integratedAction_ne_zero_of_twistedDistribution_splitTensorTest_ne_zero μF μ ρ
      (fun i => (hadm i).1) hP A χ hne i 0
    exact isSupercuspidal_of_integratedAction_selectionTest_ne_zero hϖ ψ A₀ hψ (ρ i) (hadm i)
      (hirr i) μF h
  · intro μ _
    exact sigmaOrbitalIntegralsVanishOffElliptic_splitTensor (Nat.succ_pos r) μF μ χ
      (by rw [hconv]; exact hvan)
  · let S : Set (GeneralLinear (r + 1) F) :=
      {γ | γ ∈ iwahoriRadical r ∧ coordProd ϖ γ = A₀}
    let κ := splitGLCoordinates F (r + 1) (l + 1)
    refine ⟨{δ | (List.ofFn (κ δ)).prod ∈ S}, ?_, ?_, ?_⟩
    · have hc : Continuous fun d : Fin (l + 1) → GeneralLinear (r + 1) F => (List.ofFn d).prod := by
        simp only [List.ofFn_eq_map]
        exact continuous_list_prod _ fun i _ => continuous_apply i
      exact (isOpen_selectionSet ϖ A₀).preimage (hc.comp κ.continuous)
    · obtain ⟨γ, hγ⟩ := selectionSet_nonempty hϖ A₀ (m := r)
      refine ⟨κ.symm (Fin.cons γ fun _ => 1), ?_⟩
      change (List.ofFn (κ (κ.symm (Fin.cons γ fun _ => 1)))).prod ∈ S
      rw [κ.apply_symm_apply, List.ofFn_succ]
      simpa [S] using hγ
    · intro δ hδ
      have hS : ∀ γ ∈ S, IsRegularElliptic γ ∧
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μF μγ νγ →
              orbitalIntegral γ νγ (convolutionProduct μF χ : GeneralLinear (r + 1) F → ℂ) ≠ 0 := by
        rintro γ ⟨hγ, hγA⟩
        refine ⟨isRegularElliptic_of_coordProd_ne_zero hϖ hγ (hγA ▸ hA₀), ?_⟩
        intro μγ _ _ νγ hc
        rw [hconv]
        exact orbitalIntegral_selectionTest_ne_zero hϖ hKl hA₀ hγ hγA μF μγ νγ hc
      refine ⟨(sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem μF
        (Measure.haar : Measure (GeneralLinear (r + 1) (Fin (l + 1) → F))) χ S hS δ hδ).1, ?_⟩
      intro μ _ μδ _ _ νδ hc
      exact (sigmaOrbitalIntegral_splitTensor_ne_zero_of_prod_mem μF μ χ S hS δ hδ).2 μδ νδ hc

end Langlands.BaseChange
