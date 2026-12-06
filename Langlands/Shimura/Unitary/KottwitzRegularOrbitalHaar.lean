import Langlands.Shimura.Unitary.KottwitzOrdinaryCayleyTransport
import Langlands.Shimura.Unitary.KottwitzOrdinaryCayleyVolume
import Langlands.Shimura.Unitary.KottwitzRegularTwistedTangent

/-! # A common tangent normalization for ordinary and twisted Haar measures -/

noncomputable section

open NumberField MeasureTheory Topology
open scoped TensorProduct ENNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula

section Transport

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
variable [MeasurableSpace H] [BorelSpace H]

private theorem map_biInvariantHaar (e : G ≃* H) (he : Continuous e) (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    (Measure.map e μ).IsHaarMeasure ∧ (Measure.map e μ).IsMulRightInvariant := by
  have hopen := e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective he
  have hinv := (e.toEquiv.toHomeomorphOfContinuousOpen he hopen).symm.continuous
  refine ⟨e.isHaarMeasure_map μ he hinv, ⟨fun h => ?_⟩⟩
  let g := e.symm h
  have hh : e g = h := e.apply_symm_apply h
  have hcomp : (· * h) ∘ e = e ∘ (· * g) := funext fun s => by
    change e s * h = e (s * g)
    rw [map_mul, hh]
  have hmH : Measurable (fun x : H => x * h) := measurable_id.mul_const h
  have hmG : Measurable (fun x : G => x * g) := measurable_id.mul_const g
  rw [Measure.map_map hmH he.measurable, hcomp,
    ← Measure.map_map he.measurable hmG, map_mul_right_eq_self]

private theorem map_apply_of_isCompact_preimage (e : G ≃* H) (he : Continuous e)
    (μ : Measure G) {U : Set G} {V : Set H} (h : e ⁻¹' V = U) (hU : IsCompact U) :
    Measure.map e μ V = μ U := by
  have hV : V = e '' U := by rw [← h, Set.image_preimage_eq _ e.surjective]
  have hm : MeasurableSet V := hV ▸ (hU.image he).isClosed.measurableSet
  rw [Measure.map_apply he.measurable hm, h]

end Transport

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

set_option hygiene false in
local notation "F" => BaseField p
local notation "G" => LocalPoints σ (rationalPrimePlace p)
local notation "C" x:max => twistedCentralizer (MonoidHom.id G) x

attribute [local instance] baseField_properSpace

private local instance (x : G) : T2Space (C x) :=
  letI := AlgebraInvolution.points_t2Space σ.rationalInvolution F
  inferInstance

private local instance (x : G) : LocallyCompactSpace (C x) := by
  have := baseField_locallyCompactSpace p
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution F
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution F
  exact (isClosed_twistedCentralizer_of_continuous (MonoidHom.id G) continuous_id x).locallyCompactSpace

private local instance (x : G) : SecondCountableTopology (C x) :=
  letI := points_secondCountableTopology σ.rationalInvolution F
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

private local instance (x : G) : BorelSpace (C x) := Subtype.borelSpace _

private theorem ordinaryCentralizer_mul_comm {x : G}
    (hx : ∀ q, (chartEquiv c.charts (x.1.1 : F ⊗[ℚ] A) q).charpoly.Separable)
    (s t : C x) : s * t = t * s := by
  have hmem (v : C x) : v.1.1.1.val ∈ Subalgebra.centralizer F {(x.1.1 : F ⊗[ℚ] A)} := by
    apply (Subalgebra.mem_centralizer_iff _).mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact (congrArg (fun y : G => y.1.1.val) ((mem_twistedCentralizer_id_iff x _).mp v.2)).symm
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (centralizer_commute_of_separable hx _ (hmem s) _ (hmem t)).eq
  · exact mul_comm _ _

private theorem matrix_one_column {S T : Type*} [Semiring S]
    [AddCommMonoid T] [Module S T] {d : ℕ} (b : Fin d → T) (i : Fin d) :
    ∑ k, (1 : Matrix (Fin d) (Fin d) S) k i • b k = b i := by
  simp [Matrix.one_apply]

/-- A Haar measure and its normalization by sufficiently small compact Cayley boxes
at the ordinary reference point. -/
structure ReferenceCentralizerHaar (gamma : G) where
  volume : CentralizerTangentVolume gamma
  measure : Measure (C gamma)
  isHaarMeasure : measure.IsHaarMeasure
  isMulRightInvariant : measure.IsMulRightInvariant
  boxes : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    IsCompact (cayleyBox (p := p) (MonoidHom.id G) gamma volume.basis m) ∧
    measure (cayleyBox (p := p) (MonoidHom.id G) gamma volume.basis m) =
      (volume.scale : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (m * volume.dimension)

/-- A regular ordinary point admits a bi-invariant reference Haar measure. Its scale is
the coefficient of the eventual small-box volume formula. -/
theorem nonempty_referenceCentralizerHaar {gamma : G}
    (hgamma : ∀ q, (chartEquiv c.charts (gamma.1.1 : F ⊗[ℚ] A) q).charpoly.Separable) :
    Nonempty (ReferenceCentralizerHaar gamma) := by
  let : CommGroup (C gamma) :=
    { (inferInstance : Group (C gamma)) with mul_comm := ordinaryCentralizer_mul_comm hgamma }
  let μ : Measure (C gamma) := Measure.haar
  let V := CentralizerTangentVolume.ofScale gamma 1 one_pos
  obtain ⟨scale, hscale, hboxes⟩ :=
    exists_measure_cayleyBox_base gamma (centralizer_commute_of_separable hgamma) V.basis_spec μ
  exact ⟨⟨{ V with scale := scale, scale_pos := hscale }, μ,
    inferInstance, inferInstance, hboxes⟩⟩

/-- Ordinary conjugation transports the reference Haar measure and its tangent normalization. -/
theorem ReferenceCentralizerHaar.exists_associatedOrdinaryHaar {gamma x g : G}
    (R : ReferenceCentralizerHaar gamma) (hx : g * gamma * g⁻¹ = x) :
    ∃ μ, R.volume.AssociatedOrdinaryHaar x μ := by
  have := R.isHaarMeasure
  have := R.isMulRightInvariant
  let e := ordinaryCentralizerConj hx
  have he : Continuous e := by
    apply continuous_induced_rng.mpr
    change Continuous fun s : C gamma => g * s.val * g⁻¹
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  obtain ⟨hH, hR⟩ := map_biInvariantHaar e he R.measure
  have hg : (baseGeometricPoints g)⁻¹ * baseGeometricPoints x * baseGeometricPoints g =
      baseGeometricPoints gamma := by
    rw [← map_inv, ← map_mul, ← map_mul, ← hx]
    congr 1
    group
  let b := fun i => ordinaryTangentConj g (R.volume.basis i)
  obtain ⟨m₀, hboxes⟩ := R.boxes
  refine ⟨Measure.map e R.measure, hH, hR, baseGeometricPoints g, hg, b,
    isCentralizerTangentBasis_ordinaryTangentConj hx R.volume.basis_spec,
    ⟨1, Matrix.det_one, fun i => ?_⟩, m₀, fun m hm => ?_⟩
  · rw [matrix_one_column]
    exact transportTangent_ordinaryTangentConj g (R.volume.basis i)
  · obtain ⟨hcompact, hvol⟩ := hboxes m hm
    rw [map_apply_of_isCompact_preimage e he R.measure
      (preimage_cayleyBox_ordinaryCentralizerConj hx R.volume.basis m) hcompact, hvol]

section Twisted

attribute [local instance] extensionAlgebraInst extensionScalarTowerInst

private local instance (L : PadicField.{uU} p) : CharZero L.Carrier :=
  Algebra.charZero_of_charZero (Padic p) L.Carrier

variable {D : TestDatum.{u, v, w, uU} c θ nfun j}

/-- The point isomorphism at a split exact norm transports the reference Haar measure
to the twisted centralizer with the same tangent normalization. -/
theorem ReferenceCentralizerHaar.exists_associatedTwistedHaar {gamma : G}
    (R : ReferenceCentralizerHaar gamma) (hsplit : IsSplitAbovePrime E K p)
    (hgamma : ∀ q, (chartEquiv c.charts (gamma.1.1 : F ⊗[ℚ] A) q).charpoly.Separable)
    {δ h : D.ExtensionPoints} (hh : h⁻¹ * D.norm δ * h = D.extendPoints gamma)
    (hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints gamma)
    (hC : Commute (h⁻¹ * δ * D.twist h) (D.extendPoints gamma)) :
    letI := D.extension.localData.topology
    ∃ μ, R.volume.AssociatedTwistedHaar D δ μ := by
  let := D.extension.localData.topology
  let := D.extension.localData.valuativeRel
  have := D.extension.localData.localField
  have := D.extension.localData.fieldT2
  have := extension_isTopologicalRing D
  have := AlgebraInvolution.points_t2Space σ.rationalInvolution D.extension.field.Carrier
  have := AlgebraInvolution.points_locallyCompactSpace σ.rationalInvolution D.extension.field.Carrier
  have : LocallyCompactSpace (twistedCentralizer D.twist δ) :=
    (isClosed_twistedCentralizer_of_continuous D.twist (continuous_twist D) δ).locallyCompactSpace
  have : BorelSpace (twistedCentralizer D.twist δ) := Subtype.borelSpace _
  have := R.isHaarMeasure
  have := R.isMulRightInvariant
  let e := splitCentralizerPointsEquiv hsplit hgamma hN hC
  have he : Continuous e := by
    apply continuous_induced_rng.mpr
    change Continuous fun s : C gamma => h * D.extendPoints s.val * h⁻¹
    exact (continuous_const.mul ((continuous_extendPoints D).comp continuous_subtype_val)).mul
      continuous_const
  obtain ⟨hH, hR⟩ := map_biInvariantHaar e he R.measure
  let g := D.extensionGeometricPoints h
  have hg : g⁻¹ * D.extensionGeometricPoints (D.norm δ) * g = baseGeometricPoints gamma := by
    dsimp only [g]
    rw [← map_inv, ← map_mul, ← map_mul, hh, extensionGeometricPoints_extendPoints]
  let b := fun i => splitTangent D h (R.volume.basis i)
  obtain ⟨m₁, hpre⟩ := exists_preimage_cayleyBox_splitConj hsplit hgamma hN hC R.volume.basis_spec
    (1 : Matrix (Fin R.volume.dimension) (Fin R.volume.dimension) F)
    (bδ := b) (fun i => by rw [matrix_one_column])
  obtain ⟨m₀, hboxes⟩ := R.boxes
  refine ⟨Measure.map e R.measure, hH, hR, g, hg, b,
    isCentralizerTangentBasis_splitTangent hgamma hN hC R.volume.basis_spec,
    ⟨1, Matrix.det_one, fun i => ?_⟩, max m₀ m₁, fun m hm => ?_⟩
  · rw [matrix_one_column]
    exact transportTangent_splitTangent hgamma hh (by simp) hg (R.volume.basis_spec.1 i)
  · obtain ⟨hcompact, hvol⟩ := hboxes m ((le_max_left _ _).trans hm)
    have hpre' := hpre m ((le_max_right _ _).trans hm)
    simp only [matrix_one_column] at hpre'
    rw [map_apply_of_isCompact_preimage e he R.measure hpre' hcompact, hvol]

end Twisted

end Langlands.Shimura.KottwitzLocal
