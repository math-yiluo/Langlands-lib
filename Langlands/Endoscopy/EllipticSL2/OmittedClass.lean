import Langlands.Endoscopy.EllipticSL2.TraceImage

/-! # Independent transfer on an omitted elliptic square class -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

/-- The parameters `d i` all lie outside the square class of `e`. For nonzero
parameters, `e * d i` is a square exactly when `e / d i` is a square. -/
def OmitsSquareClass {K : Type*} [Field K] {ι : Type*} (d : ι → K) (e : K) : Prop :=
  ∀ i, ¬ IsSquare (e * d i)

private def insertAtNone {ι : Type*} {P : Option ι → Sort*} (x : P none)
    (y : ∀ i, P (some i)) : ∀ j, P j
  | none => x
  | some i => y i

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [hd : ∀ i, Fact (¬ IsSquare (d i))]
  [ms : ∀ i, MeasurableSpace (Torus (d i))] [bs : ∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [ht : ∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

/-- At a missing elliptic parameter any even smooth test can be prescribed while
preserving all listed transfers and all regular stable integrals. -/
theorem exists_realTransfer_omitted {e : ℝ} [he : Fact (¬ IsSquare e)]
    (ho : OmitsSquareClass d e) [me : MeasurableSpace (Torus e)] [be : BorelSpace (Torus e)]
    (de : Measure (Torus e)) [he' : de.IsHaarMeasure] (b s : ℝˣ)
    (f₀ : groupTests) (g : torusTests e) (hg : ∀ z, g.val z⁻¹ = g.val z) :
    ∃ f, SameRealRegularIntegrals μ f f₀ ∧ realTransfer b μ de s f = g ∧
      ∀ i, realTransfer (a i) μ (dt i) (t i) f = realTransfer (a i) μ (dt i) (t i) f₀ := by
  obtain ⟨f₁,hf₁⟩ := (mem_range_realTransfer b μ de s g).mpr hg
  let D (j : Option ι) := j.elim e d
  let _ : ∀ j, Fact (¬ IsSquare (D j)) := insertAtNone he hd
  let _ : ∀ j, MeasurableSpace (Torus (D j)) := insertAtNone me ms
  let _ : ∀ j, BorelSpace (Torus (D j)) := insertAtNone be bs
  let Δ : ∀ j, Measure (Torus (D j)) := insertAtNone de dt
  let _ : ∀ j, (Δ j).IsHaarMeasure := insertAtNone he' ht
  let A (j : Option ι) := j.elim b a
  let T (j : Option ι) := j.elim s t
  let G (j : Option ι) := realTransfer (A j) μ (Δ j) (T j) (j.elim f₁ fun _ => f₀)
  have h := traceCompatible_realTransfer μ D Δ A T
  have hex := exists_realTransfers_iff_traceCompatible μ D Δ A T f₀ G
  simp_rw [allRealTransfers_iff] at hex
  have hw : ∃ f, SameRealRegularIntegrals μ f f₀ ∧ ∀ j, G j =
      realTransfer (A j) μ (Δ j) (T j) f := by
    apply hex.mpr
    intro i j z w hz hw heq
    cases i <;> cases j
    · exact h f₁ none none z w hz hw heq
    · exact (ho _ (isSquare_of_regular_sameTrace hz heq)).elim
    · exact (ho _ (isSquare_of_regular_sameTrace hw heq.symm)).elim
    · exact h f₀ _ _ z w hz hw heq
  obtain ⟨f,hf,heq⟩ := hw
  exact ⟨f,hf,(heq none).symm.trans hf₁,fun i => (heq (some i)).symm⟩

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance omittedClassTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance omittedClassValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance omittedClassLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance omittedClassCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance omittedClassProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [hd : ∀ i, Fact (¬ IsSquare (d i))]
  [ms : ∀ i, MeasurableSpace (Torus (d i))] [bs : ∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [ht : ∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

/-- At a missing elliptic parameter any even Schwartz–Bruhat test can be prescribed
while preserving all listed transfers and all regular stable integrals. -/
theorem exists_padicTransfer_omitted {e : F.Carrier} [he : Fact (¬ IsSquare e)]
    (ho : OmitsSquareClass d e) [me : MeasurableSpace (Torus e)] [be : BorelSpace (Torus e)]
    (de : Measure (Torus e)) [he' : de.IsHaarMeasure] (b : NontrivialAdditiveCharacter F)
    (s : F.Carrierˣ) (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (g : SchwartzBruhat (Torus e))
    (hg : ∀ z, g z⁻¹ = g z) :
    ∃ f, SameRegularStableIntegrals μ f f₀ ∧ padicTransfer e b μ de s f = g ∧
      ∀ i, padicTransfer (d i) (ψ i) μ (dt i) (t i) f = padicTransfer (d i) (ψ i) μ (dt i) (t i) f₀ := by
  have hm : g ∈ LinearMap.range (padicTransfer e b μ de s) := by
    rw [range_padicTransfer]
    exact hg
  obtain ⟨f₁,hf₁⟩ := hm
  let D (j : Option ι) := j.elim e d
  let _ : ∀ j, Fact (¬ IsSquare (D j)) := insertAtNone he hd
  let _ : ∀ j, MeasurableSpace (Torus (D j)) := insertAtNone me ms
  let _ : ∀ j, BorelSpace (Torus (D j)) := insertAtNone be bs
  let Δ : ∀ j, Measure (Torus (D j)) := insertAtNone de dt
  let _ : ∀ j, (Δ j).IsHaarMeasure := insertAtNone he' ht
  let A (j : Option ι) := j.elim b ψ
  let T (j : Option ι) := j.elim s t
  let G (j : Option ι) := padicTransfer (D j) (A j) μ (Δ j) (T j) (j.elim f₁ fun _ => f₀)
  have h := traceCompatible_padicTransfer μ D Δ A T
  have hex := exists_padicTransfers_iff_traceCompatible μ D Δ A T f₀ G
  simp_rw [allPadicTransfers_iff] at hex
  have hw : ∃ f, SameRegularStableIntegrals μ f f₀ ∧ ∀ j, G j =
      padicTransfer (D j) (A j) μ (Δ j) (T j) f := by
    apply hex.mpr
    intro i j z w hz hw heq
    cases i <;> cases j
    · exact h f₁ none none z w hz hw heq
    · exact (ho _ (isSquare_of_regular_sameTrace hz heq)).elim
    · exact (ho _ (isSquare_of_regular_sameTrace hw heq.symm)).elim
    · exact h f₀ _ _ z w hz hw heq
  obtain ⟨f,hf,heq⟩ := hw
  exact ⟨f,hf,(heq none).symm.trans hf₁,fun i => (heq (some i)).symm⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
