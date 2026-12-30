import Langlands.Endoscopy.Parameter.ArthurDecompositionProof
import Langlands.Endoscopy.CoTempered.MixedTadicLabels
import Langlands.Endoscopy.CoTempered.MixedLabelPlane
import Langlands.Endoscopy.CoTempered.MixedPairStrings
import Langlands.Endoscopy.TwistedGL.UnitaryStringRowsProof
import Langlands.Representation.Classification.TadicSpehHeads
import Langlands.Representation.Classification.SpehPairEqualCenter
import Langlands.Representation.Classification.ConjugateLanglandsData
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.Classification.MultisegmentHeadClassificationProof

/-! # Unitary row quotients for a pair of representations with A-parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData SegmentCenter
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- `|w|^((b-1-2j)/2)` written with the square root of the Artin norm. -/
theorem half_zpow_eq_artinPower (w : weilSubgroup F E) (b j : ℕ) :
    ((artinNorm F E).half w : ℂ) ^ ((b : ℤ) - 1 - 2 * (j : ℤ)) =
      (artinPower F E (((b : ℝ) - 1) / 2 - (j : ℝ)) w : ℂ) := by
  have hpos := (artinNorm F E).positive w
  change ((Real.sqrt ((artinNorm F E).norm w) : ℝ) : ℂ) ^ _ =
    (((artinNorm F E).norm w ^ (((b : ℝ) - 1) / 2 - (j : ℝ)) : ℝ) : ℂ)
  rw [← Complex.ofReal_zpow, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hpos.le]
  congr 2
  push_cast
  ring

/-- The trace of `φ ⊠ S_b` at `((w, x), diag(|w|^(1/2), |w|^(-1/2)))` is the trace of the
string of twists `φ |·|^((b-1)/2 - k)`, `0 ≤ k < b`, at `(w, x)`. -/
theorem trace_temperedArthurBlock {e : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) e)
    (b : ℕ+) (w : weilSubgroup F E) (x : SL₂) :
    Matrix.trace (Matrix.of (temperedArthurBlock φ b ((w, x), (artinNorm F E).diagonal w))) =
      ∑ k : Fin b, Matrix.trace
        ((twistL (artinPower F E (((b : ℝ) - 1) / 2 - (k : ℕ))) φ).val (w, x)).val := by
  refine Eq.trans ?_ (Finset.sum_congr rfl fun k _ =>
    (trace_twistL_artinPower φ (((b : ℝ) - 1) / 2 - (k : ℕ)) w x).symm)
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag, Matrix.of_apply, temperedArthurBlock, ArthurBlocks.arthurEntry_diagonal,
    half_zpow_eq_artinPower, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [↓reduceIte]
  ring

/-- The trace of the associated L-parameter of an A-parameter conjugate to a sum of blocks
`φ i ⊠ S_(b i)`: the sum over `i` and `k < b i` of the traces of `φ i |·|^((b i-1)/2 - k)`. -/
theorem trace_associated_of_blocks {N r : ℕ} (Y : ARep nonarchimedean (weilSubgroup F E) N)
    {e : Fin r → ℕ} (φ : ∀ i, LRep nonarchimedean (weilSubgroup F E) (e i)) (b : Fin r → ℕ+)
    (σ : (Σ i, Fin (e i) × Fin (b i)) ≃ Fin N) (g : ComplexGL N)
    (hg : ∀ t : ASource nonarchimedean (weilSubgroup F E),
      (g : Matrix (Fin N) (Fin N) ℂ) * (Y.val t).val =
        Matrix.reindex σ σ (Matrix.blockDiagonal' fun i => temperedArthurBlock (φ i) (b i) t) *
          (g : Matrix (Fin N) (Fin N) ℂ))
    (w : weilSubgroup F E) (x : SL₂) :
    Matrix.trace ((associatedArtinRep Y).val (w, x)).val =
      ∑ i, ∑ k : Fin (b i), Matrix.trace
        ((twistL (artinPower F E (((b i : ℝ) - 1) / 2 - (k : ℕ))) (φ i)).val (w, x)).val := by
  let t : ASource nonarchimedean (weilSubgroup F E) := ((w, x), (artinNorm F E).diagonal w)
  change Matrix.trace (Y.val t).val = _
  have hc : (g : Matrix (Fin N) (Fin N) ℂ) * (Y.val t).val * (g⁻¹ : ComplexGL N).val =
      Matrix.reindex σ σ (Matrix.blockDiagonal' fun i => temperedArthurBlock (φ i) (b i) t) := by
    rw [hg t, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [← Matrix.trace_units_conj g, hc]
  have hr : Matrix.trace (Matrix.reindex σ σ
      (Matrix.blockDiagonal' fun i => temperedArthurBlock (φ i) (b i) t)) =
      Matrix.trace (Matrix.blockDiagonal' fun i => temperedArthurBlock (φ i) (b i) t) :=
    Equiv.sum_comp σ.symm (fun z => (Matrix.blockDiagonal' fun i =>
      temperedArthurBlock (φ i) (b i) t) z z)
  rw [hr]
  refine (Matrix.trace_blockDiagonal'
    (fun i => Matrix.of (temperedArthurBlock (φ i) (b i) t))).trans ?_
  exact Finset.sum_congr rfl fun i _ => trace_temperedArthurBlock (φ i) (b i) w x

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- An irreducible tempered L-parameter of positive rank has a single segment as label, and
that segment has center `0`. -/
theorem exists_centered_label (h₀ : IsSupercuspidalCorrespondence _ c₀) {e : ℕ} (he : 0 < e)
    (φ : LRep nonarchimedean (weilSubgroup F E) e) (ht : TemperedL φ)
    (irr : ∀ U : Submodule ℂ (Fin e → ℂ),
      (∀ z, ∀ v ∈ U, (φ.val z).val.mulVec v ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ Δ : (fieldData F E).Segment.{max u l,u}, artinLabel c₀ φ = {Δ} ∧ HasCenter Δ 0 := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} φ he
  have := B.single irr
  let i := (B.e.symm ⟨0, he⟩).1
  refine ⟨(B.X i).seg c₀, ?_, (B.X i).center c₀ h₀ (B.det_norm ht i)⟩
  rw [artinLabel_congr c₀ φ (B.X i).rep (B.X i).pos (fun w b => by
    rw [B.trace, Finset.sum_eq_single i]
    · intro j _ hne
      exact (hne (Subsingleton.elim j i)).elim
    · intro hi
      exact (hi (Finset.mem_univ i)).elim)]
  exact (B.X i).label c₀

/-- The sum of the centered twists of the one-segment multisegment `{Δ}` is the Speh
multisegment of `Δ`. -/
theorem sum_singleton_twist_eq_speh (Δ : (fieldData F E).Segment.{max u l,u}) (k : ℕ) :
    ∑ i : Fin k, ({Δ} : (fieldData F E).Multisegment.{max u l,u}).twist
      (((k : ℝ) - 1) / 2 - (i : ℕ)) = spehSegmentMultisegment Δ k := by
  simp only [Multisegment.twist, Multiset.map_singleton]
  simpa only [Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn,
    Function.comp_apply] using! (Multiset.sum_map_singleton
      (List.ofFn (fun i : Fin k => Δ.twist (((k : ℝ) - 1) / 2 - (i : ℕ))) :
        Multiset (fieldData F E).Segment.{max u l,u}))

/-- The degree of a multisegment is additive over a finite sum. -/
theorem multisegment_degree_sum {ι : Type*} [Fintype ι]
    (f : ι → (fieldData F E).Multisegment.{max u l,u}) :
    (∑ x, f x).degree = ∑ x, (f x).degree :=
  map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Segment.degree)) f
    Finset.univ

/-- If every A-parameter of a row decomposes into blocks `φ ⊠ S_b` with `φ` irreducible and
tempered, then the representation of the row has as Langlands label a sum of Speh
multisegments of segments with center `0`. -/
theorem HasParameter.decomposedHead (hD : ArthurDecompositionStatement.{u})
    {c : FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    (hc : IsFullCorrespondence (E.asPadicField (p := p)) c)
    {m : ℕ} {d : Fin m → ℕ} {Y : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}
    {π : MixedSign.Space.{u,max u l} F E (∑ j, d j)} {h : 0 < ∑ j, d j}
    (hp : HasParameter c Y π h) :
    ∃ (k : ℕ) (Δ : Fin k → (fieldData F E).Segment.{max u l,u}) (b : Fin k → ℕ),
      (∀ i, HasCenter (Δ i) 0) ∧ (∀ i, 0 < b i) ∧
      ∑ i, b i * (Δ i).degree = ∑ j, d j ∧
      (∑ i, spehSegmentMultisegment (Δ i) (b i)).IsLanglandsHead π := by
  obtain ⟨c₀, h₀, hasm⟩ := assemblyOfFull hc
  choose r e φ b σ g he ht hirr hg using fun j => hD F E (Y j)
  choose Δ hΔ hcen using fun x : Σ j, Fin (r j) =>
    exists_centered_label c₀ h₀ (he x.1 x.2) (φ x.1 x.2) (ht x.1 x.2) (hirr x.1 x.2)
  have key : ∀ φ₀ : LRep nonarchimedean (weilSubgroup F E) (∑ j, d j),
      (∀ w x, Matrix.trace (φ₀.val (w, x)).val =
        ∑ j, Matrix.trace ((associatedArtinRep (Y j)).val (w, x)).val) →
      artinLabel c₀ φ₀ = ∑ x : Σ j, Fin (r j),
        spehSegmentMultisegment (Δ x) (b x.1 x.2 : ℕ) := by
    intro φ₀ hφ₀
    let X : ∀ y : (Σ x : Σ j, Fin (r j), Fin (b x.1 x.2)),
        LRep nonarchimedean (weilSubgroup F E) (e y.1.1 y.1.2) := fun y =>
      twistL (artinPower F E (((b y.1.1 y.1.2 : ℝ) - 1) / 2 - (y.2 : ℕ))) (φ y.1.1 y.1.2)
    have htr : ∀ w x, Matrix.trace (φ₀.val (w, x)).val =
        ∑ y, Matrix.trace ((X y).val (w, x)).val := by
      intro w x
      rw [hφ₀, Fintype.sum_sigma, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ =>
        trace_associated_of_blocks (Y j) (φ j) (b j) (σ j) (g j) (hg j) w x
    rw [artinLabel_sum_fintype c₀ φ₀ X (fun y => he _ _) htr, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_singleton_twist_eq_speh (Δ x) (b x.1 x.2 : ℕ), ← hΔ x]
    exact Finset.sum_congr rfl fun k _ => artinLabel_twist c₀ h₀ (he x.1 x.2) (φ x.1 x.2) _
  have pull : ∀ φ : LRep nonarchimedean (localWeilGroup (E.asPadicField (p := p))) (∑ j, d j),
      (∀ w x, Matrix.trace (φ.val (w, x)).val = ∑ j, Matrix.trace
        ((associatedArtinRep (Y j)).val (standaloneWeilEquiv F E w, x)).val) →
      BlockLabel c₀ (artinWD _ h φ) (∑ x : Σ j, Fin (r j),
        spehSegmentMultisegment (Δ x) (b x.1 x.2 : ℕ)) := by
    intro φ hφ
    let φ₀ := changeWeil (standaloneWeilEquiv F E).symm φ
    have h1 : changeWeil (standaloneWeilEquiv F E) φ₀ = φ := by
      apply Subtype.ext
      apply MonoidHom.ext
      intro z
      change φ.val ((standaloneWeilEquiv F E).symm (standaloneWeilEquiv F E z.1), z.2) = φ.val z
      rw [ContinuousMulEquiv.symm_apply_apply]
    have hs := artinLabel_spec c₀ φ₀ h
    rw [key φ₀ (fun w x => by
      have hw := hφ ((standaloneWeilEquiv F E).symm w) x
      rw [ContinuousMulEquiv.apply_symm_apply] at hw
      exact hw), h1] at hs
    exact hs
  obtain ⟨φL, hφL, -⟩ := id hp
  let ε := Fintype.equivFin (Σ j, Fin (r j))
  refine ⟨Fintype.card (Σ j, Fin (r j)), fun i => Δ (ε.symm i),
    fun i => (b (ε.symm i).1 (ε.symm i).2 : ℕ), fun i => hcen _, fun i => PNat.pos _, ?_, ?_⟩
  · have hdeg : (∑ x : Σ j, Fin (r j),
        spehSegmentMultisegment (Δ x) (b x.1 x.2 : ℕ)).degree = ∑ j, d j :=
      (pull φL hφL).degree
    rw [multisegment_degree_sum] at hdeg
    simp only [spehSegmentMultisegment_degree] at hdeg
    rw [← hdeg]
    exact Equiv.sum_comp ε.symm (fun x => (b x.1 x.2 : ℕ) * (Δ x).degree)
  · have hM : ∑ i, spehSegmentMultisegment (Δ (ε.symm i)) (b (ε.symm i).1 (ε.symm i).2 : ℕ) =
        ∑ x : Σ j, Fin (r j), spehSegmentMultisegment (Δ x) (b x.1 x.2 : ℕ) :=
      Equiv.sum_comp ε.symm (fun x => spehSegmentMultisegment (Δ x) (b x.1 x.2 : ℕ))
    beta_reduce
    rw [hM]
    exact hp.head hasm pull

section Rows
open GeneralLinear NormalizedIntertwining

/-- If the representation of every row of `B` has as Langlands label a sum of Speh
multisegments `u(Δ j, b j)` of segments with center `0` whose degrees fill the row, then the
rows are unitary quotients for strings of discrete series: the strings have the lengths
`b j`, and the discrete series are the segment heads of the `Δ j`. -/
theorem rowQuotients_of_centeredHeads {K : PadicField.{u} p}
    (ψ : letI := K.canonicalTopologicalData.topology
      HarmonicAnalysis.UnitaryAdditiveCharacter K.Carrier)
    (ν : Langlands.LocalFactor.PadicAbelian.SelfDualHaar K.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N}
    (π : NormalizedIntertwining.Blocks.{u, max u l} K.canonicalTopologicalData B)
    (hrow : ∀ i, ∃ (k : ℕ) (Δ : Fin k → K.canonicalTopologicalData.Segment.{max u l, u})
      (b : Fin k → ℕ), (∀ j, HasCenter (Δ j) 0) ∧ (∀ j, 0 < b j) ∧
      ∑ j, b j * (Δ j).degree = B.size i ∧
      (∑ j, spehSegmentMultisegment (Δ j) (b j)).IsLanglandsHead (π i)) :
    ∃ (A : TwistedGL.Strings B) (τ : A.Series.{u, l} K), A.DiscreteSeries K τ ∧
      TwistedGL.UnitaryRowQuotients K B A.rows (A.weightBlocks K τ) A.rowWeights π := by
  let T := K.canonicalTopologicalData
  choose k Δ b hcen hb hsize hπ using hrow
  choose ρ hρ hΔ using fun i j => SpehPair.exists_unitary_of_hasCenter (hcen i j)
  let n : ∀ i, Fin (k i) → ℕ := fun i j => (Δ i j).length
  have hn : ∀ i j, 0 < n i j := fun i j => (Δ i j).length_pos
  let Δ₀ : ∀ i, Fin (k i) → T.Segment.{max u l, u} := fun i j =>
    tadicCenteredSegment (ρ i j) (n i j) (hn i j) 0
  have hΔ₀ : ∀ i j, Δ i j = Δ₀ i j := by
    intro i j
    have h := hΔ i j
    rw [neg_zero, Segment.twist_zero] at h
    exact h
  let A : TwistedGL.Strings B :=
    { count := k
      degree := b
      dimension := fun i j => (Δ₀ i j).degree
      degree_pos := hb
      dimension_pos := fun i j => (Δ₀ i j).degree_pos
      rank := fun i => by
        refine Eq.trans ?_ (hsize i)
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hΔ₀ i j] }
  let τ : A.Series.{u, l} K := fun i j => tadicSegmentHead (ρ i j) (hn i j)
  have hτ : A.DiscreteSeries K τ := fun i j =>
    tadicSpehDatum_isDiscreteSeries (ρ i j) (hn i j) (hρ i j) (b i j) (hb i j)
  obtain ⟨-, ⟨J, hJ⟩, hrows⟩ := TwistedGL.unitaryStringRows.{u, l} K ψ ν A τ hτ
  refine ⟨A, τ, hτ, ?_⟩
  intro i
  obtain ⟨hq, hu⟩ := hrows J hJ i
  let := T.topology
  have hp := bernsteinUnitaryProductIrreducibility.{u, l} K T (B.size i)
    (A.stringShape i) (J i) fun j => ⟨(hJ i j).2.1.1,
      spehUnitarizability.{u, l} K T (A.spehDatum K τ i j) (hJ i j).1 (J i j) (hJ i j)⟩
  have hhead := irreducibleLanglandsHeadProduct.{u, l} K T (B.size i) (A.stringShape i)
    (fun j => spehSegmentMultisegment (Δ₀ i j) (b i j)) (J i)
    (fun j => SpehDatum.IsSpeh.isLanglandsHead (A.spehDatum K τ i j) (Δ₀ i j) rfl
      (isSegmentHead_tadicSegmentHead (ρ i j) (hn i j)) (hJ i j)) hp.1
  have hπ' : (∑ j, spehSegmentMultisegment (Δ₀ i j) (b i j)).IsLanglandsHead (π i) := by
    have h := hπ i
    rw [Finset.sum_congr rfl fun j _ => congrArg (fun Γ => spehSegmentMultisegment Γ (b i j))
      (hΔ₀ i j)] at h
    exact h
  obtain ⟨e⟩ := (multisegmentHeadClassification.{u, l} K T _ _ _ (π i) (A.rowProducts K J i)
    hπ' hhead).mp rfl
  exact ⟨IsIrreducibleQuotient.of_targetEquiv hq (SmoothRep.equivOfIso e.symm),
    (isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso e)).mpr hu⟩

end Rows

section Pair
open GeneralLinear

/-- The two rows of the ordered two-block shape carry sums of Speh multisegments of centered
segments filling the rows. -/
theorem pairRows_centeredHeads (hD : ArthurDecompositionStatement.{u})
    {c : FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    (hc : IsFullCorrespondence (E.asPadicField (p := p)) c)
    {m₁ m₂ N : ℕ} {d₁ : Fin m₁ → ℕ} {d₂ : Fin m₂ → ℕ}
    {Y₁ : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d₁ j)}
    {Y₂ : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d₂ j)}
    (P : MixedSign.Space.{u,max u l} F E (∑ j, d₁ j))
    (Q : MixedSign.Space.{u,max u l} F E (∑ j, d₂ j))
    (h₁ : 0 < ∑ j, d₁ j) (h₂ : 0 < ∑ j, d₂ j) (h : (∑ j, d₁ j) + ∑ j, d₂ j = N)
    (hp₁ : HasParameter.{u,t,l} c Y₁ P h₁) (hp₂ : HasParameter.{u,t,l} c Y₂ Q h₂) :
    ∀ i, ∃ (k : ℕ) (Δ : Fin k → (fieldData F E).Segment.{max u l, u}) (b : Fin k → ℕ),
      (∀ j, HasCenter (Δ j) 0) ∧ (∀ j, 0 < b j) ∧
      ∑ j, b j * (Δ j).degree = (BlockShape.ofPair _ _ h₁ h₂ h).size i ∧
      (∑ j, spehSegmentMultisegment (Δ j) (b j)).IsLanglandsHead
        (pairBlocks.{u, l} h₁ h₂ h P Q i) := by
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => i.elim0) i) i
  · exact hp₁.decomposedHead hD hc
  · exact hp₂.decomposedHead hD hc

/-- `MixedPairStringsStatement` follows from the decomposition of A-parameters into blocks
`φ ⊠ S_b`. -/
theorem mixedPairStrings_of_decomposition (hD : ArthurDecompositionStatement.{u}) :
    MixedPairStringsStatement.{u, t, l} := by
  intro p _ F E ψ ν c hc m₁ m₂ N d₁ d₂ Y₁ Y₂ P Q h₁ h₂ h hp₁ hp₂ K B
  exact rowQuotients_of_centeredHeads (K := K) (B := B) ψ ν (pairBlocks.{u, l} h₁ h₂ h P Q)
    (pairRows_centeredHeads hD hc P Q h₁ h₂ h hp₁ hp₂)

end Pair

/-- Realize both representations as unitary quotients of the corresponding rows of
centered discrete-series strings. -/
theorem mixedPairStrings : MixedPairStringsStatement.{u, t, l} :=
  mixedPairStrings_of_decomposition arthurDecomposition

end Langlands.Endoscopy.CoTempered.MixedOperators
