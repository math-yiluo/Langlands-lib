import Langlands.Endoscopy.EllipticSL2.CentralTests
import Langlands.Endoscopy.EllipticSL2.TraceImage

/-! # Simultaneous elliptic SL₂ transfer with prescribed central sign -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

/-- The trace condition for an arbitrary family together with the central law
for transfer from a given sign of the central involution. -/
def CentralTraceCompatible {F : Type} [NontriviallyNormedField F] {ι : Type*} (d : ι → F)
    [∀ i, Fact (¬ IsSquare (d i))] [∀ i, MeasurableSpace (Torus (d i))]
    (dt : ∀ i, Measure (Torus (d i))) (L : ι → ℂ) (t : ι → Fˣ) (ε : ℂ)
    (g : ∀ i, Torus (d i) → ℂ) : Prop :=
  TraceCompatible d dt L t g ∧ ∀ i, HasTransferSign ε (g i)

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)

/-- The real image on a fixed central eigenspace at prescribed stable integrals. -/
theorem exists_realTransfers_central_iff {ε : ℂ} (hε : ε ^ 2 = 1) (f₀ : groupTests)
    (h₀ : HasCentralSign ε f₀.val) (g : ∀ i, torusTests (d i)) :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧
      ∀ i, AllRealTransfers (a i) μ (dt i) (t i) f (g i)) ↔
      CentralTraceCompatible d dt (fun i => realLambda (a i)) t ε (fun i => (g i).val) := by
  have h := exists_realTransfers_iff_traceCompatible μ d dt a t f₀ g
  simp_rw [allRealTransfers_iff] at h ⊢
  rw [hasCentralSign_iff_realNegTest] at h₀
  have sign (w : groupTests) (i : ι) := hasTransferSign_iff_of_central (ε := ε)
    (g := realTransfer (a i) μ (dt i) (t i) w)
    (k := realTransfer (a i) μ (dt i) (t i) (realNegTest w))
    (realTransfer_central (a i) μ (dt i) (t i) w)
  constructor
  · rintro ⟨f,hf,hs,he⟩
    refine ⟨h.mp ⟨f,hs,he⟩, fun i => ?_⟩
    change HasTransferSign ε (g i).val
    rw [he i, sign f i, hasCentralSign_iff_realNegTest.mp hf, map_smul]
  · rintro ⟨ht,hg⟩
    obtain ⟨w,_,hw⟩ := h.mpr ht
    let v := centralAverage realNegTest ε w
    have hv (i : ι) : g i = realTransfer (a i) μ (dt i) (t i) v := by
      rw [hw i]
      apply Eq.symm
      apply map_centralAverage _ _ hε
      apply (sign w i).mp
      rw [← hw i]
      exact hg i
    let k := (2 : ℂ)⁻¹ • (v - f₀)
    have hk : realNegTest k = ε • k := by
      have hj : realNegTest v = ε • v := centralAverage_sign _ _ realNegTest_involutive hε w
      unfold k
      rw [map_smul, map_sub, hj, h₀, smul_comm ε (2 : ℂ)⁻¹, smul_sub ε v f₀]
    refine ⟨f₀ + k - realReflection k, hasCentralSign_iff_realNegTest.mpr ?_,
      sameRealRegularIntegrals_of_reflection μ k (sub_add_cancel _ _), fun i => ?_⟩
    · rw [map_sub, map_add, realNegTest_reflection, hk, h₀, map_smul, smul_sub, smul_add]
    · rw [map_sub, map_add, realTransfer_reflection, sub_neg_eq_add, add_assoc, ← two_smul ℂ]
      unfold k
      rw [map_smul, map_sub, hv i, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
      abel

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance centralImageTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance centralImageValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance centralImageLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance centralImageCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField

private local instance centralImageProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)

/-- The p-adic image on a fixed central eigenspace at prescribed stable integrals. -/
theorem exists_padicTransfers_central_iff {ε : ℂ} (hε : ε ^ 2 = 1)
    (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (h₀ : HasCentralSign ε f₀)
    (g : ∀ i, SchwartzBruhat (Torus (d i))) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧ SameRegularStableIntegrals μ f f₀ ∧
      ∀ i, AllPadicTransfers μ (dt i) (ψ i) (t i) f (g i)) ↔
      CentralTraceCompatible d dt (fun i => padicLambda (d i) (ψ i)) t ε (fun i => g i) := by
  simp_rw [allPadicTransfers_iff]
  have sign (w : SchwartzBruhat (SL(2, F.Carrier))) (i : ι) := hasTransferSign_iff_of_central (ε := ε)
    (g := padicTransfer (d i) (ψ i) μ (dt i) (t i) w)
    (k := padicTransfer (d i) (ψ i) μ (dt i) (t i) (negTest w))
    (nonarchimedeanTransfer_central (d i) μ (dt i) (padicLambda (d i) (ψ i)) (t i) w)
  constructor
  · rintro ⟨f,hf,_,he⟩
    simp_rw [he]
    refine ⟨traceCompatible_padicTransfer μ d dt ψ t f, fun i => ?_⟩
    apply (sign f i).mpr
    rw [hasCentralSign_iff_negTest.mp hf, map_smul]
  · rintro ⟨h,hg⟩
    have hc := fun i => (g i).continuous
    have hL := fun i => padicLambda_ne_zero (d i) (ψ i)
    obtain ⟨J,hJ,r,hd,hr⟩ := exists_finite_squareClass_representatives d
    obtain ⟨w,hw,_,he⟩ := padicTransfer_prescribe μ (fun j => d (r j))
      (fun j => dt (r j)) (fun j => ψ (r j)) (fun j => t (r j)) hd f₀ (fun j => g (r j))
      (fun j => h.inv hL hc (r j))
    let f := centralAverage negTest ε w
    have hf := centralAverage_differences negTest ε dilateTest negTest_dilateTest hw
    rw [map_sub, centralAverage_fixed _ _ hε _ (hasCentralSign_iff_negTest.mp h₀)] at hf
    refine ⟨f,hasCentralSign_iff_negTest.mpr (centralAverage_sign _ _ negTest_involutive hε w),
      sameRegularStableIntegrals_of_sub_mem μ hf, ?_⟩
    have hrep (i : ι) : ∃ k, IsSquare (d i * d k) ∧ (g k : Torus (d k) → ℂ) =
        padicTransfer (d k) (ψ k) μ (dt k) (t k) f := by
      obtain ⟨j,hj⟩ := hr i
      refine ⟨r j,hj,?_⟩
      rw [he j]
      apply congrArg Subtype.val
      apply Eq.symm
      apply map_centralAverage _ _ hε
      apply (sign w (r j)).mp
      rw [← he j]
      exact hg (r j)
    have eq := h.eq_of_representatives hL (traceCompatible_padicTransfer μ d dt ψ t f) hc
      (fun i => (padicTransfer (d i) (ψ i) μ (dt i) (t i) f).continuous) hrep
    exact fun i => Subtype.ext (congrFun eq i)

end Padic

end Langlands.Endoscopy.EllipticSL2
