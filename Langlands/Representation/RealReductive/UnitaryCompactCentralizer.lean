import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Langlands.Representation.RealReductive.UnitaryCartan
import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Shimura.Unitary.SignatureProductTraceForm
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Definite collision blocks and their centralizer mass -/

open Filter Function Langlands.Shimura Langlands.TraceFormula Matrix
open MeasureTheory MeasureTheory.Measure Set Topology

open private centralizerLie_eq_skewCommutant from Langlands.Representation.RealReductive.UnitaryCartan.MeasureTransport

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" q:max => (productUnitaryGroup ι n q)
local notation "Angles" => TorusAngles ι n
local notation "p₀" => definiteSignature ι n
local notation "Z" q:max θ:max => (pointCentralizer ι n q (torusPoint ι n q θ))

/-- Every eigenspace of the reference diagonal point is contained in one
signature block. -/
def HasDefiniteCollisionBlocks (p : ι → ℕ) (θ : Angles) : Prop :=
  ∀ (i : ι) (k l : Fin n), circlePoint (θ (i, k)) = circlePoint (θ (i, l)) →
    (k.val < p i ↔ l.val < p i)

theorem hasDefiniteCollisionBlocks_iff (θ : Angles) :
    HasDefiniteCollisionBlocks p θ ↔ noncompactCollisionCount ι n p θ = 0 := by
  unfold noncompactCollisionCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h r hr
    have hr' := (Finset.mem_filter.mp hr).2
    exact (not_lt_of_ge hr'.2.1) ((h r.1 r.2.1 r.2.2 hr'.2.2).mp hr'.1)
  · intro h i k l he
    constructor
    · intro hk
      by_contra hl
      exact h (i, k, l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, le_of_not_gt hl, he⟩)
    · intro hl
      by_contra hk
      exact h (i, l, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, le_of_not_gt hk, he.symm⟩)

theorem weylRatio_eq_one_of_hasDefiniteCollisionBlocks [DecidableEq ι] {θ : Angles}
    (h : HasDefiniteCollisionBlocks p θ) : weylRatio ι n p θ = 1 := by
  have heq : realStabilizer ι n p θ = complexStabilizer ι n θ := by
    apply Finset.filter_eq_self.mpr
    intro w hw i k
    exact h i (w i k) k ((Finset.mem_filter.mp hw).2 i k)
  have hcard : (complexStabilizer ι n θ).card ≠ 0 := by
    refine (Finset.card_pos.mpr ⟨1, ?_⟩).ne'
    simp [complexStabilizer]
  simp only [weylRatio, heq, div_self (Nat.cast_ne_zero.mpr hcard : (_ : ℝ) ≠ 0)]

variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem adjoints_eq_of_commute_angleMatrices {θ : Angles} {X : A}
    (h : HasDefiniteCollisionBlocks p θ) (hX : Commute X (angleMatrices ι n θ)) :
    productUnitaryInvolution ι n p X = productUnitaryInvolution ι n p₀ X := by
  ext i k l
  change signatureAdjoint n (p i) (X i) k l = signatureAdjoint n n (X i) k l
  simp only [ComplexMatrix.signatureAdjoint_entry, Fin.isLt, ite_true, one_mul, mul_one]
  by_cases he : circlePoint (θ (i, l)) = circlePoint (θ (i, k))
  · have hs := h i l k he
    by_cases hl : l.val < p i
    · simp [hl, hs.mp hl]
    · have hk : ¬ k.val < p i := fun hk => hl (hs.mpr hk)
      simp [hl, hk]
  · have hx : X i l k = 0 := (mul_diagonal_eq_diagonal_mul_iff.mp
      (congrFun hX.eq i)) l k he
    simp [hx]

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_torusPointCentralizer_iff {q : ι → ℕ} {θ : Angles} {g : G q} :
    g ∈ Z q θ ↔ Commute (g.val.val : A) (angleMatrices ι n θ) := by
  change g ∈ twistedCentralizer (MonoidHom.id _) (torusPoint ι n q θ) ↔ _
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    exact congrArg (unitaryMatrices ι n q) h
  · intro h
    exact Subtype.ext (Units.ext h.eq)

omit [Fintype ι] [DecidableEq ι] in
private theorem mem_unitary_iff_definite {θ : Angles} {u : Aˣ} (h : HasDefiniteCollisionBlocks p θ)
    (hu : Commute u.val (angleMatrices ι n θ)) : u ∈ G p ↔ u ∈ G p₀ := by
  rw [AlgebraInvolution.mem_unitary_iff, AlgebraInvolution.mem_unitary_iff,
    adjoints_eq_of_commute_angleMatrices h hu]

private def centralizerOfCommute {q : ι → ℕ} {θ : Angles} (u : Aˣ) (hu : u ∈ G q)
    (hc : Commute u.val (angleMatrices ι n θ)) : Z q θ :=
  ⟨⟨u, hu⟩, (mem_torusPointCentralizer_iff (q := q) (θ := θ) (g := ⟨u, hu⟩)).mpr hc⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem centralizerOfCommute_val {q : ι → ℕ} {θ : Angles} (u : Aˣ) (hu : u ∈ G q)
    (hc : Commute u.val (angleMatrices ι n θ)) :
    (centralizerOfCommute u hu hc).val.val = u := rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem commute_of_mem_angleCentralizer {q : ι → ℕ} {θ : Angles} (x : Z q θ) :
    Commute x.val.val.val (angleMatrices ι n θ) :=
  (mem_torusPointCentralizer_iff (q := q) (θ := θ) (g := x.val)).mp x.property

private def nestedSubgroupEquiv {L : Type*} [Group L] [TopologicalSpace L]
    {S T : Subgroup L} {H : Subgroup S} {K : Subgroup T}
    (f : H → K) (g : K → H) (hf : ∀ x, (f x).val.val = x.val.val)
    (hg : ∀ x, (g x).val.val = x.val.val) : H ≃ₜ* K where
  toFun := f
  invFun := g
  left_inv x := Subtype.ext (Subtype.ext ((hg (f x)).trans (hf x)))
  right_inv x := Subtype.ext (Subtype.ext ((hf (g x)).trans (hg x)))
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change (f (x * y)).val.val = (f x).val.val * (f y).val.val
    rw [hf, hf, hf]
    rfl
  continuous_toFun := by
    apply (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.continuous_iff.mpr
    change Continuous (fun x : H => (f x).val.val)
    rw [show (fun x : H => (f x).val.val) = (fun x : H => x.val.val) from funext hf]
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.continuous_iff.mpr
    change Continuous (fun x : K => (g x).val.val)
    rw [show (fun x : K => (g x).val.val) = (fun x : K => x.val.val) from funext hg]
    exact continuous_subtype_val.comp continuous_subtype_val

private theorem nestedSubgroupEquiv_val {L : Type*} [Group L] [TopologicalSpace L]
    {S T : Subgroup L} {H : Subgroup S} {K : Subgroup T}
    (f : H → K) (g : K → H) (hf : ∀ x, (f x).val.val = x.val.val)
    (hg : ∀ x, (g x).val.val = x.val.val) (x : H) :
    (nestedSubgroupEquiv f g hf hg x).val.val = x.val.val := hf x

private def transportCentralizer {q r : ι → ℕ} {θ : Angles}
    (h : ∀ u : Aˣ, Commute u.val (angleMatrices ι n θ) → u ∈ G q → u ∈ G r)
    (x : Z q θ) : {y : Z r θ // y.val.val = x.val.val} :=
  let hx := commute_of_mem_angleCentralizer x
  let hy := h _ hx x.val.property
  ⟨centralizerOfCommute x.val.val hy hx, centralizerOfCommute_val x.val.val hy hx⟩

/-- A centralizer with definite collision blocks and its compact-form
centralizer are the same group of matrices. -/
def definiteCentralizerEquiv {θ : Angles} (h : HasDefiniteCollisionBlocks p θ) :
    Z p θ ≃ₜ* Z p₀ θ := by
  let forward := fun (u : Aˣ) hx => (mem_unitary_iff_definite (u := u) h hx).mp
  let backward := fun (u : Aˣ) hx => (mem_unitary_iff_definite (u := u) h hx).mpr
  let f := transportCentralizer (q := p) (r := p₀) (θ := θ) forward
  let g := transportCentralizer (q := p₀) (r := p) (θ := θ) backward
  exact nestedSubgroupEquiv (fun x => (f x).val) (fun x => (g x).val)
    (fun x => (f x).property) (fun x => (g x).property)

omit [Fintype ι] [DecidableEq ι] in
private theorem unitaryMatrices_definiteCentralizerEquiv {θ : Angles}
    (h : HasDefiniteCollisionBlocks p θ) (x : Z p θ) :
    unitaryMatrices ι n p₀ (definiteCentralizerEquiv h x).val =
      unitaryMatrices ι n p x.val := by
  unfold definiteCentralizerEquiv
  exact congrArg Units.val (nestedSubgroupEquiv_val _ _ _ _ x)

omit [DecidableEq ι] in
/-- The product unitary group of definite signature is compact. -/
theorem compactSpace_definiteUnitaryGroup : CompactSpace (G p₀) := by
  let S : Submonoid A := Submonoid.pi univ fun _ => Matrix.unitaryGroup (Fin n) ℂ
  have hS : IsCompact (S : Set A) := isCompact_univ_pi fun _ =>
    Langlands.Archimedean.UnitaryFinitePolynomial.isCompact_unitary n
  let σ := productUnitaryInvolution ι n p₀
  have hσ : Continuous (σ : A → A) := σ.linear.continuous_of_finiteDimensional
  have hclosed : IsClosed (G p₀ : Set Aˣ) := by
    rw [show (G p₀ : Set Aˣ) = {u : Aˣ | u.val * σ u.val = 1} from Set.ext σ.mem_unitary_iff]
    exact isClosed_eq (Units.continuous_val.mul (hσ.comp Units.continuous_val)) continuous_const
  have hmem {u : Aˣ} (hu : u ∈ G p₀) : u.val ∈ S := by
    intro i _
    apply Matrix.mem_unitaryGroup_iff.mpr
    have hg := congrFun ((AlgebraInvolution.mem_unitary_iff σ u).mp hu) i
    change u.val i * signatureAdjoint n n (u.val i) = 1 at hg
    rwa [signatureAdjoint_self_apply] at hg
  refine isCompact_iff_compactSpace.mp ((Submonoid.units_isCompact hS).of_isClosed_subset hclosed ?_)
  exact fun u hu => S.mem_units_of_val_mem_inv_val_mem (hmem hu) (hmem ((G p₀).inv_mem hu))

omit [DecidableEq ι] in
theorem compactSpace_torusPointCentralizer_of_hasDefiniteCollisionBlocks {θ : Angles}
    (h : HasDefiniteCollisionBlocks p θ) : CompactSpace (Z p θ) := by
  have : CompactSpace (G p₀) := compactSpace_definiteUnitaryGroup
  have hclosed : IsClosed (Z p₀ θ : Set (G p₀)) := by
    show IsClosed (twistedCentralizer (MonoidHom.id _) (torusPoint ι n p₀ θ) : Set (G p₀))
    rw [twistedCentralizer_id]
    exact Set.isClosed_centralizer _
  have : CompactSpace (Z p₀ θ) := isCompact_iff_compactSpace.mp hclosed.isCompact
  exact (definiteCentralizerEquiv h).toHomeomorph.symm.compactSpace

omit [Fintype ι] [DecidableEq ι] in
theorem centralizerLie_eq_definite_of_hasDefiniteCollisionBlocks {θ : Angles}
    (h : HasDefiniteCollisionBlocks p θ) :
    centralizerLie ι n p (angleMatrices ι n θ) =
      centralizerLie ι n p₀ (angleMatrices ι n θ) := by
  rw [centralizerLie_eq_skewCommutant, centralizerLie_eq_skewCommutant]
  ext X
  change (_ = -X ∧ _) ↔ (_ = -X ∧ _)
  exact ⟨fun ⟨hs, hc⟩ => ⟨(adjoints_eq_of_commute_angleMatrices h hc).symm.trans hs, hc⟩,
    fun ⟨hs, hc⟩ => ⟨(adjoints_eq_of_commute_angleMatrices h hc).trans hs, hc⟩⟩

omit [DecidableEq ι] in
theorem centralizerLie_trace_nondegenerate (θ : Angles) :
    ((productMatrixTraceForm (I := ι) (n := n)).restrict
      (centralizerLie ι n p (angleMatrices ι n θ))).Nondegenerate := by
  rw [centralizerLie_eq_skewCommutant]
  let g := torusPoint ι n p θ
  refine productMatrixTraceForm_nondegenerate_skewCommutant p g.val (1 : ℝˣ)
    (fun i => Langlands.BaseChange.isSemisimple_toLin'_diagonal _) ?_
  simpa only [Units.val_one, map_one, productUnitaryInvolution]
    using (AlgebraInvolution.mem_unitary_iff _ _).mp g.property

omit [DecidableEq ι] in
/-- A common positive trace density with nondegenerate trace pairing fixes the
Haar scalar. -/
theorem eq_of_unitaryHasTraceDensity {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (μ ν : Measure H) [IsHaarMeasure μ] [IsHaarMeasure ν]
    {mat : H → A} {V : Submodule ℝ A} {c : ℝ} (hc : 0 < c)
    (hB : ((productMatrixTraceForm (I := ι) (n := n)).restrict V).Nondegenerate)
    (hμ : HasTraceDensity ι n μ mat V c) (hν : HasTraceDensity ι n ν mat V c) : μ = ν := by
  let b := Module.finBasis ℝ V
  let s := haarScalarFactor μ ν
  have hs : μ = s • ν := isMulLeftInvariant_eq_smul μ ν
  let S (ε : ℝ) : Set H := mat ⁻¹'
    ((fun X : V => NormedSpace.exp (X.val : A)) '' {X | ∀ i, |b.repr X i| < ε})
  let C := c * Real.sqrt |(Matrix.of fun i j =>
    ∑ τ : ι, (Matrix.trace ((b i).val τ * (b j).val τ)).re).det|
  have hgram : (Matrix.of fun i j => ∑ τ : ι,
      (Matrix.trace ((b i).val τ * (b j).val τ)).re) =
      LinearMap.BilinForm.toMatrix b ((productMatrixTraceForm (I := ι) (n := n)).restrict V) := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, productMatrixTraceForm_apply]
  have hC : 0 < C := by
    exact mul_pos hc (Real.sqrt_pos.2 (abs_pos.2 (hgram ▸
      (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)))
  have hlimμ : Tendsto (fun ε : ℝ => (μ (S ε)).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 C) := hμ b
  have hlimν : Tendsto (fun ε : ℝ => (ν (S ε)).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 C) := hν b
  have hlim : Tendsto (fun ε : ℝ => (μ (S ε)).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 ((s : ℝ) * C)) := by
    apply (tendsto_const_nhds.mul hlimν).congr
    intro ε
    rw [hs, Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_assoc]
  have heq : s = 1 := NNReal.eq <|
    mul_right_cancel₀ hC.ne' ((tendsto_nhds_unique hlim hlimμ).trans (one_mul C).symm)
  rwa [heq, one_smul] at hs

/-- The two trace-normalized centralizer Haar masses agree when the collision
blocks are definite. -/
theorem centralizerMass_eq_compactFormMass_of_hasDefiniteCollisionBlocks {θ : Angles}
    (h : HasDefiniteCollisionBlocks p θ) {μ : Measure (G p)} {c : ℝ} (hc : 0 < c)
    (M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c)
    (N : CompactFormMeasures ι n θ c) : M.centralizer univ = N.centralizer univ := by
  let e := definiteCentralizerEquiv h
  let η := M.centralizer.map e
  have : CompactSpace (Z p₀ θ) := compactSpace_torusPointCentralizer_of_hasDefiniteCollisionBlocks
    (fun _ k l _ => iff_of_true k.isLt l.isLt)
  have : SecondCountableTopology (Z p₀ θ) := by
    let : SecondCountableTopology A :=
      inferInstanceAs (SecondCountableTopology (ι → Fin n → Fin n → ℂ))
    let : SecondCountableTopology Aᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
    let : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
    let : SecondCountableTopology (G p₀) := TopologicalSpace.Subtype.secondCountableTopology _
    exact TopologicalSpace.Subtype.secondCountableTopology (Z p₀ θ : Set (G p₀))
  have : IsHaarMeasure M.centralizer := M.haar
  have : IsHaarMeasure η := e.isHaarMeasure_map M.centralizer
  have : IsHaarMeasure N.centralizer := N.haar
  have he : MeasurableEmbedding (e : Z p θ → Z p₀ θ) := e.toHomeomorph.measurableEmbedding
  have hpreimage (S : Set A) :
      e ⁻¹' ((fun g : Z p₀ θ => unitaryMatrices ι n p₀ g.val) ⁻¹' S) =
        (fun g : Z p θ => unitaryMatrices ι n p g.val) ⁻¹' S := by
    ext g
    change unitaryMatrices ι n p₀ (e g).val ∈ S ↔ unitaryMatrices ι n p g.val ∈ S
    rw [unitaryMatrices_definiteCentralizerEquiv h]
  have hd : HasTraceDensity ι n η (fun g : Z p₀ θ => unitaryMatrices ι n p₀ g.val)
      (centralizerLie ι n p₀ (angleMatrices ι n θ)) c := by
    have hMd := M.density
    change HasTraceDensity ι n M.centralizer (fun g : Z p θ => unitaryMatrices ι n p g.val)
      (centralizerLie ι n p (angleMatrices ι n θ)) c at hMd
    rw [centralizerLie_eq_definite_of_hasDefiniteCollisionBlocks h] at hMd
    intro b
    convert hMd b using 1
    funext ε
    dsimp only [η]
    rw [he.map_apply, hpreimage]
  have hmeasure : η = N.centralizer := eq_of_unitaryHasTraceDensity _ _ hc
    (centralizerLie_trace_nondegenerate θ) hd N.density
  rw [← hmeasure]
  dsimp only [η]
  rw [he.map_apply, preimage_univ]

end

end Langlands.RealReductive
