import Langlands.Representation.RealReductive.UnitaryCartan.WeylClasses
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy

/-! # Transport of trace-normalized unitary orbital measures -/

open Filter MeasureTheory MeasureTheory.Measure Set
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.Shimura
open Langlands.Shimura.KottwitzReal
open scoped Topology

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" p:max => productUnitaryGroup ι n p

section Density

open scoped Matrix.Norms.Operator

variable {H H' : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace H'] [MeasurableSpace H'] [BorelSpace H']
    {μ : Measure H} {c : ℝ}

private def traceGram {V : Submodule ℝ A} {d : ℕ} (b : Module.Basis (Fin d) ℝ V) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => productMatrixTraceForm (I := ι) (n := n) (b i : A) (b j : A)

private def densityBox {V : Submodule ℝ A} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (ε : ℝ) : Set A :=
  (fun X : V => NormedSpace.exp (X : A)) '' {X | ∀ i, |b.repr X i| < ε}

omit [TopologicalSpace H] [BorelSpace H] in
private theorem hasTraceDensity_basis {mat : H → A} {V : Submodule ℝ A}
    (hμ : HasTraceDensity ι n μ mat V c) {d : ℕ} (b : Module.Basis (Fin d) ℝ V) :
    Tendsto (fun ε : ℝ => (μ (mat ⁻¹' densityBox (ι := ι) (n := n) b ε)).toReal / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(traceGram (ι := ι) (n := n) b).det|)) := by
  have hd : Module.finrank ℝ V = d := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  subst d
  simpa only [densityBox, traceGram, productMatrixTraceForm_apply] using hμ b

/-- Mapping a measure by a homeomorphism compatible with a trace-preserving matrix
algebra equivalence preserves the trace-density scale. -/
theorem HasTraceDensity.map_of_algEquiv {mat : H → A} {mat' : H' → A}
    {V V' : Submodule ℝ A}
    (hμ : HasTraceDensity ι n μ mat V c)
    (φ : H ≃ₜ H') (F : A ≃ₐ[ℝ] A) (hV : V.map F.toLinearMap = V')
    (hmat : ∀ x, mat' (φ x) = F (mat x))
    (htrace : ∀ X Y : A, productMatrixTraceForm (F X) (F Y) = productMatrixTraceForm X Y) :
    HasTraceDensity ι n (μ.map φ) mat' V' c := by
  let e := F.toLinearEquiv.ofSubmodules V V' hV
  intro b'
  let b := b'.map e.symm
  have hb : b.map e = b' := by
    ext i
    simp only [b, Module.Basis.map_apply, e.apply_symm_apply]
  have hGram : traceGram (ι := ι) (n := n) b' = traceGram (ι := ι) (n := n) b := by
    rw [← hb]
    ext i j
    exact htrace (b i) (b j)
  have hexp (X : V) :
      F (NormedSpace.exp (X : A)) = NormedSpace.exp ((e X : V') : A) :=
    NormedSpace.map_exp F.toRingHom F.toLinearMap.continuous_of_finiteDimensional _
  have hbox (ε : ℝ) : F ⁻¹' densityBox b' ε = densityBox b ε := by
    rw [← hb]
    ext x
    change F x ∈ densityBox (b.map e) ε ↔ x ∈ densityBox b ε
    constructor
    · rintro ⟨Y, hY, he⟩
      refine ⟨e.symm Y, ?_, F.injective ?_⟩
      · simpa only [mem_ofPred_eq, Module.Basis.map_repr, LinearEquiv.trans_apply] using hY
      · rw [hexp, e.apply_symm_apply]
        exact he
    · rintro ⟨X, hX, rfl⟩
      refine ⟨e X, ?_, (hexp X).symm⟩
      simpa only [mem_ofPred_eq, Module.Basis.map_repr, LinearEquiv.trans_apply,
        e.symm_apply_apply] using hX
  have hmass (ε : ℝ) : (μ.map φ) (mat' ⁻¹' densityBox b' ε) =
      μ (mat ⁻¹' densityBox b ε) := by
    rw [show μ.map φ = μ.map φ.toMeasurableEquiv from rfl, MeasurableEquiv.map_apply,
      ← preimage_comp, show mat' ∘ φ.toMeasurableEquiv = F ∘ mat from funext hmat,
      preimage_comp, hbox]
  have hlim := hasTraceDensity_basis hμ b
  rw [← hGram] at hlim
  change Tendsto (fun ε : ℝ =>
    ((μ.map φ) (mat' ⁻¹' densityBox b' ε)).toReal / (2 * ε) ^ _) _ _
  simp only [hmass]
  simpa only [traceGram, productMatrixTraceForm_apply] using hlim

end Density

section Conjugation

variable {p : ι → ℕ}

local notation "idG" => MonoidHom.id (G p)

omit [Fintype ι] in
private theorem centralizerLie_eq_skewCommutant (δ : A) :
    centralizerLie ι n p δ = skewCommutant (productUnitaryInvolution ι n p) δ := by
  ext X
  rw [centralizerLie, Submodule.mem_inf, LinearMap.mem_ker, Subalgebra.mem_toSubmodule,
    Subalgebra.mem_centralizer_iff]
  change (X + productUnitaryInvolution ι n p X = 0 ∧ ∀ g ∈ ({δ} : Set A), g * X = X * g) ↔
    productUnitaryInvolution ι n p X = -X ∧ X * δ = δ * X
  rw [add_comm, add_eq_zero_iff_eq_neg]
  simp only [mem_singleton_iff, forall_eq]
  exact and_congr_right fun _ => eq_comm

private theorem centralizer_density_conj (x δ : G p)
    {μ : Measure (pointCentralizer ι n p δ)} {c : ℝ}
    (hμ : HasTraceDensity ι n μ (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p δ)) c) :
    HasTraceDensity ι n (μ.map (twistedCentralizerConj idG x δ))
      (fun h => unitaryMatrices ι n p h.1)
      (centralizerLie ι n p (unitaryMatrices ι n p (twistedConj idG x δ))) c := by
  let σ := productUnitaryInvolution ι n p
  let F := unitsConjAlgEquiv (x : Aˣ)
  have hx : (x.val : A) * σ x.val = algebraMap ℝ A ((1 : ℝˣ) : ℝ) := by
    simpa using (σ.mem_unitary_iff x.val).mp x.property
  apply HasTraceDensity.map_of_algEquiv hμ
    (twistedCentralizerConj idG x δ).toHomeomorph F
  · simp only [centralizerLie_eq_skewCommutant]
    exact map_skewCommutant_unitsConjAlgEquiv σ x.val 1 hx _
  · intro h
    rfl
  · intro X Y
    simpa only [F, unitsConjAlgEquiv_apply, inv_inv] using
      productMatrixTraceForm_units_conj (x.val⁻¹) X Y

/-- Transport a unitary orbit package by conjugation, using the conjugation
homeomorphism on the centralizer and left translation on the coset space. -/
def OrbitMeasures.conj {μG : Measure (G p)} [IsMulLeftInvariant μG]
    {δ : G p} {c : ℝ} (M : OrbitMeasures ι n p μG δ c) (x : G p) :
    OrbitMeasures ι n p μG (twistedConj idG x δ) c where
  centralizer := M.centralizer.map (twistedCentralizerConj idG x δ)
  haar := by
    let := M.haar
    exact (twistedCentralizerConj idG x δ).isHaarMeasure_map M.centralizer
  rightInvariant := by
    let := M.rightInvariant
    exact map_twistedCentralizerConj_isMulRightInvariant_borel idG x δ M.centralizer
  density := centralizer_density_conj x δ M.density
  quotient := M.quotient.map (twistedQuotientConj idG x δ)
  compatible := by
    let := M.rightInvariant
    exact isCompatible_twistedQuotientConj_borel idG x δ M.centralizer μG M.quotient M.compatible

/-- Conjugate unitary points have transported orbit packages with equal orbital integrals. -/
theorem OrbitMeasures.exists_conj {μG : Measure (G p)} [IsMulLeftInvariant μG]
    {δ δ' : G p} {c : ℝ} (M : OrbitMeasures ι n p μG δ c) (h : IsConj δ δ') :
    ∃ M' : OrbitMeasures ι n p μG δ' c, ∀ f,
      orbitalIntegral δ' M'.quotient f = orbitalIntegral δ M.quotient f := by
  obtain ⟨x, hx⟩ := isConj_iff.mp h
  have hδ : twistedConj idG x⁻¹ δ = δ' := by
    simpa using hx
  clear hx
  subst δ'
  exact ⟨M.conj x⁻¹, fun f =>
    twistedOrbitalIntegral_twistedQuotientConj idG x⁻¹ δ M.quotient f⟩

private theorem exists_centralizer_measure_conj {δ δ' : G p} (h : IsConj δ δ')
    (μ : Measure (pointCentralizer ι n p δ)) [IsHaarMeasure μ] {c : ℝ}
    (hμ : HasTraceDensity ι n μ (fun x => unitaryMatrices ι n p x.1)
      (centralizerLie ι n p (unitaryMatrices ι n p δ)) c) :
    ∃ μ' : Measure (pointCentralizer ι n p δ'), IsHaarMeasure μ' ∧
      HasTraceDensity ι n μ' (fun x => unitaryMatrices ι n p x.1)
        (centralizerLie ι n p (unitaryMatrices ι n p δ')) c ∧ μ' univ = μ univ := by
  obtain ⟨x, hx⟩ := isConj_iff.mp h
  have hδ : twistedConj idG x⁻¹ δ = δ' := by
    simpa using hx
  clear hx
  subst δ'
  let e := twistedCentralizerConj idG x⁻¹ δ
  refine ⟨μ.map e, e.isHaarMeasure_map μ, centralizer_density_conj x⁻¹ δ hμ, ?_⟩
  change (μ.map e.toHomeomorph.toMeasurableEquiv) univ = μ univ
  rw [MeasurableEquiv.map_apply, preimage_univ]

end Conjugation

variable [DecidableEq ι]

/-- The compact-form normalization at a Weyl translate can be obtained from the one
at the original point with the same volume ratio. -/
theorem CompactFormMeasures.exists_permuteUnitaryAngles
    {θ₀ : TorusAngles ι n} {c : ℝ} (N : CompactFormMeasures ι n θ₀ c)
    (w : UnitaryWeylGroup ι n) :
    ∃ N' : CompactFormMeasures ι n (permuteUnitaryAngles w θ₀) c, N'.volume = N.volume := by
  let p := definiteSignature ι n
  have hw : w ∈ signatureWeylSubgroup (n := n) p := fun i k =>
    iff_of_true (w i k).isLt k.isLt
  let := N.haar
  obtain ⟨μ, hhaar, hμ, hmass⟩ :=
    exists_centralizer_measure_conj (isConj_permuteUnitaryAngles p w hw θ₀) N.centralizer N.density
  refine ⟨{ torus := N.torus
            torusHaar := N.torusHaar
            torusDensity := N.torusDensity
            centralizer := μ
            haar := hhaar
            density := hμ }, ?_⟩
  simp only [CompactFormMeasures.volume, hmass]

end Langlands.RealReductive
