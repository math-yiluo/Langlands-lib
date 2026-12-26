import Langlands.Endoscopy.EllipticSL2.CentralImage
import Langlands.Endoscopy.EllipticSL2.OrbitCoverage

/-! # Prescribing a missing elliptic transfer at fixed central sign -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

section Character

variable {F : Type} [NontriviallyNormedField F] {d : F}

theorem torusMinusOne_ne_one [CharZero F] (d : F) : torusMinusOne d ≠ 1 := by
  intro h
  have he := congrArg (fun z : Torus d => z.val.val.re) h
  change (-1 : Extension d).re = (1 : Extension d).re at he
  simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at he
  have h₂ : (2 : F) = 0 := by linear_combination -he
  exact two_ne_zero h₂

/-- A scalar multiple of the inversion average of a continuous character. -/
def symmetrizedCharacter (θ : Torus d →ₜ* ℂˣ) (c : ℂ) : Torus d → ℂ :=
  (c / 2) • ((fun z => (θ z : ℂ)) + (fun z => (θ⁻¹ z : ℂ)))

theorem symmetrizedCharacter_apply (θ : Torus d →ₜ* ℂˣ) (c : ℂ) (z : Torus d) :
    symmetrizedCharacter θ c z = c / 2 * ((θ z : ℂ) + (θ z⁻¹ : ℂ)) := by
  rw [map_inv]
  rfl

/-- The central law and inversion symmetry allow any value at the identity. -/
theorem exists_central_torus_test [CharZero F] [Fact (¬ IsSquare d)] (hs : CharactersSeparate (Torus d))
    (S : Submodule ℂ (Torus d → ℂ)) (hS : ∀ θ : Torus d →ₜ* ℂˣ, (fun z => (θ z : ℂ)) ∈ S)
    {ε : ℂ} (hε : ε ^ 2 = 1) (c : ℂ) :
    ∃ g : S, HasTransferSign ε g.val ∧ (∀ z, g.val z⁻¹ = g.val z) ∧ g.val 1 = c := by
  have hβ : (normWeight d (-1) * ε) ^ 2 = 1 := by
    rw [mul_pow, normWeight_sq (neg_ne_zero.mpr one_ne_zero), hε, one_mul]
  obtain ⟨θ,hθ⟩ : ∃ θ : Torus d →ₜ* ℂˣ, (θ (torusMinusOne d) : ℂ) = normWeight d (-1) * ε := by
    rcases sq_eq_one_iff.mp hβ with h | h
    · exact ⟨1, h.symm⟩
    obtain ⟨θ,hθ⟩ := hs _ _ (torusMinusOne_ne_one d)
    have ht : (θ (torusMinusOne d) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, torusMinusOne_sq, map_one, Units.val_one]
    refine ⟨θ, ?_⟩
    rw [h]
    apply (sq_eq_one_iff.mp ht).resolve_left
    intro he
    apply hθ
    rw [map_one]
    exact Units.ext he
  refine ⟨⟨symmetrizedCharacter θ c, S.smul_mem _ (S.add_mem (hS θ) (hS θ⁻¹))⟩, ?_, ?_, ?_⟩
  · intro z
    have hi : (torusMinusOne d)⁻¹ = torusMinusOne d := inv_eq_of_mul_eq_one_right
      (by rw [← sq, torusMinusOne_sq])
    simp only [symmetrizedCharacter_apply, mul_inv_rev, hi, map_mul, Units.val_mul, hθ]
    ring
  · intro z
    change symmetrizedCharacter θ c z⁻¹ = symmetrizedCharacter θ c z
    rw [symmetrizedCharacter_apply, symmetrizedCharacter_apply, inv_inv, add_comm]
  · change symmetrizedCharacter θ c 1 = c
    rw [symmetrizedCharacter_apply, inv_one, map_one, Units.val_one]
    ring

end Character

private def extendFamily {ι : Type*} {P : Option ι → Sort*} (x : P none)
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

/-- The missing transfer may be prescribed independently within its central sign. -/
theorem exists_realTransfer_central_omitted {e : ℝ} [he : Fact (¬ IsSquare e)]
    (ho : OmitsSquareClass d e) [me : MeasurableSpace (Torus e)] [be : BorelSpace (Torus e)]
    (de : Measure (Torus e)) [he' : de.IsHaarMeasure] (b s : ℝˣ)
    {ε : ℂ} (hε : ε ^ 2 = 1)
    (f₀ : groupTests) (h₀ : HasCentralSign ε f₀.val) (g : torusTests e) (hs : HasTransferSign ε g.val)
    (hg : ∀ z, g.val z⁻¹ = g.val z) :
    ∃ f : groupTests, HasCentralSign ε f.val ∧
      SameRealRegularIntegrals μ f f₀ ∧ realTransfer b μ de s f = g ∧
      ∀ i, realTransfer (a i) μ (dt i) (t i) f = realTransfer (a i) μ (dt i) (t i) f₀ := by
  obtain ⟨w,_,hw,hi⟩ := exists_realTransfer_omitted μ d dt a t ho de b s f₀ g hg
  let D (j : Option ι) := j.elim e d
  let _ : ∀ j, Fact (¬ IsSquare (D j)) := extendFamily he hd
  let _ : ∀ j, MeasurableSpace (Torus (D j)) := extendFamily me ms
  let _ : ∀ j, BorelSpace (Torus (D j)) := extendFamily be bs
  let Δ : ∀ j, Measure (Torus (D j)) := extendFamily de dt
  let _ : ∀ j, (Δ j).IsHaarMeasure := extendFamily he' ht
  let A (j : Option ι) := j.elim b a
  let T (j : Option ι) := j.elim s t
  have hsign (j : Option ι) : HasTransferSign ε (realTransfer (A j) μ (Δ j) (T j) w).val := by
    cases j with
    | none =>
      change HasTransferSign ε (realTransfer b μ de s w).val
      rw [hw]
      exact hs
    | some i =>
      change HasTransferSign ε (realTransfer (a i) μ (dt i) (t i) w).val
      rw [hi i]
      apply (hasTransferSign_iff_of_central (g := realTransfer (a i) μ (dt i) (t i) f₀)
        (k := realTransfer (a i) μ (dt i) (t i) (realNegTest f₀)) (realTransfer_central (a i) μ (dt i) (t i) f₀)).mpr
      rw [hasCentralSign_iff_realNegTest.mp h₀, map_smul]
  obtain ⟨f,hf,hf₀,he⟩ := (exists_realTransfers_central_iff μ D Δ A T hε f₀ h₀
    (fun j => realTransfer (A j) μ (Δ j) (T j) w)).mpr ⟨traceCompatible_realTransfer μ D Δ A T w,hsign⟩
  simp_rw [allRealTransfers_iff] at he
  exact ⟨f,hf,hf₀,(he none).symm.trans hw,fun i => (he (some i)).symm.trans (hi i)⟩

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance centralOmissionTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance centralOmissionValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance centralOmissionLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance centralOmissionCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier
attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance centralOmissionProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

set_option maxHeartbeats 1600000

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [hd : ∀ i, Fact (¬ IsSquare (d i))]
  [ms : ∀ i, MeasurableSpace (Torus (d i))] [bs : ∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [ht : ∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

/-- The missing transfer may be prescribed independently within its central sign. -/
theorem exists_padicTransfer_central_omitted {e : F.Carrier} [he : Fact (¬ IsSquare e)]
    (ho : OmitsSquareClass d e) [me : MeasurableSpace (Torus e)] [be : BorelSpace (Torus e)]
    (de : Measure (Torus e)) [he' : de.IsHaarMeasure] (b : NontrivialAdditiveCharacter F)
    (s : F.Carrierˣ) {ε : ℂ} (hε : ε ^ 2 = 1)
    (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (h₀ : HasCentralSign ε f₀) (g : SchwartzBruhat (Torus e))
    (hs : HasTransferSign ε g)
    (hg : ∀ z, g z⁻¹ = g z) :
    ∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧
      SameRegularStableIntegrals μ f f₀ ∧ padicTransfer e b μ de s f = g ∧
      ∀ i, padicTransfer (d i) (ψ i) μ (dt i) (t i) f = padicTransfer (d i) (ψ i) μ (dt i) (t i) f₀ := by
  obtain ⟨w,_,hw,hi⟩ := exists_padicTransfer_omitted μ d dt ψ t ho de b s f₀ g hg
  let D (j : Option ι) := j.elim e d
  let _ : ∀ j, Fact (¬ IsSquare (D j)) := extendFamily he hd
  let _ : ∀ j, MeasurableSpace (Torus (D j)) := extendFamily me ms
  let _ : ∀ j, BorelSpace (Torus (D j)) := extendFamily be bs
  let Δ : ∀ j, Measure (Torus (D j)) := extendFamily de dt
  let _ : ∀ j, (Δ j).IsHaarMeasure := extendFamily he' ht
  let A (j : Option ι) := j.elim b ψ
  let T (j : Option ι) := j.elim s t
  have hsign (j : Option ι) : HasTransferSign ε (padicTransfer (D j) (A j) μ (Δ j) (T j) w) := by
    cases j with
    | none =>
      change HasTransferSign ε (padicTransfer e b μ de s w)
      rw [hw]
      exact hs
    | some i =>
      change HasTransferSign ε (padicTransfer (d i) (ψ i) μ (dt i) (t i) w)
      rw [hi i]
      apply (hasTransferSign_iff_of_central (g := padicTransfer (d i) (ψ i) μ (dt i) (t i) f₀)
        (k := padicTransfer (d i) (ψ i) μ (dt i) (t i) (negTest f₀)) (nonarchimedeanTransfer_central (d i) μ (dt i) (padicLambda (d i) (ψ i)) (t i) f₀)).mpr
      rw [hasCentralSign_iff_negTest.mp h₀, map_smul]
  obtain ⟨f,hf,hf₀,he⟩ := (exists_padicTransfers_central_iff μ D Δ A T hε f₀ h₀
    (fun j => padicTransfer (D j) (A j) μ (Δ j) (T j) w)).mpr ⟨traceCompatible_padicTransfer μ D Δ A T w,hsign⟩
  simp_rw [allPadicTransfers_iff] at he
  exact ⟨f,hf,hf₀,(he none).symm.trans hw,fun i => (he (some i)).symm.trans (hi i)⟩

end Padic

end Langlands.Endoscopy.EllipticSL2
