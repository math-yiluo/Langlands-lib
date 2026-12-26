import Langlands.Endoscopy.EllipticSL2.RegularComparisonData
import Langlands.Endoscopy.EllipticSL2.StableSign

/-! # Simultaneous regular comparison with a fixed central character -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology


/-- Both regular orbital equations for every non-norm, compatible quotient
measure family and continuous choice of χ-data with inverse restriction. -/
def AllComparisonTransfers {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
    {d : F} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
    [MeasurableSpace (Torus d)]
    (μ : Measure (SL(2, F))) (dt : Measure (Torus d)) (v : AbsoluteValue F ℝ) (L : ℂ)
    (t : Fˣ) (f : SL(2, F) → ℂ) (φ : genuineSpace d)
    (A : ∀ ρ : (Extension d)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom) : Prop :=
  ∀ (u : Fˣ), u ∉ normSubgroup d → ∀ m : RegularMeasures d u,
    (∀ z hz, CompatibleOrbits μ dt (m z hz)) → TransfersComparisonFamily f v L t m φ A

section Real

open RealSheets

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → ℝ) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure] (a t : ι → ℝˣ)


theorem allComparisonTransfers_real_iff {e : ℝ} [Fact (¬ IsSquare e)]
    [MeasurableSpace (Torus e)] [BorelSpace (Torus e)] (de : Measure (Torus e)) [de.IsHaarMeasure]
    (b r : ℝˣ) (f : groupTests) (φ : genuineSpace e)
    (A : ∀ ρ : (Extension e)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom) :
    AllComparisonTransfers μ de AbsoluteValue.abs (realLambda b) r f.val φ A ↔
      RegularComparisonData φ A (realTransfer b μ de r f).val :=
  transfersComparisonFamily_all_iff (localStatement.2.1 e).1 _ _ _ _ μ de
    ((realLambda_sq b).trans (weight_neg_one e).symm)
    (fun _ hu _ h => (transfers_iff_eq_realTransfer b μ de r hu h f _).mpr rfl)
    ⟨realChi e,realChi_isChi e⟩

theorem exists_realComparisonFamily_iff_stableSign {ε : ℂ} (hε : ε ^ 2 = 1) (f₀ : groupTests)
    (φ : ∀ i, genuineSpace (d i))
    (A : ∀ i, ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom) :
    (∃ f : groupTests, HasCentralSign ε f.val ∧ SameRealRegularIntegrals μ f f₀ ∧
      ∀ i, AllComparisonTransfers μ (dt i) AbsoluteValue.abs (realLambda (a i)) (t i)
        f.val (φ i) (A i)) ↔ HasStableSign μ ε f₀.val ∧
      ∃! g : ∀ i, torusTests (d i),
        CentralTraceCompatible d dt (fun i => realLambda (a i)) t ε (fun i => (g i).val) ∧
        ∀ i, RegularComparisonData (φ i) (A i) (g i).val := by
  simp_rw [allComparisonTransfers_real_iff]
  have he := exists_realTransfers_iff_stableSign μ d dt a t hε f₀
  simp_rw [allRealTransfers_iff] at he
  constructor
  · rintro ⟨f,hf,hs,ha⟩
    let g : ∀ i, torusTests (d i) := fun i => realTransfer (a i) μ (dt i) (t i) f
    obtain ⟨hs₀,hg⟩ := (he g).mp ⟨f,hf,hs,fun _ => rfl⟩
    refine ⟨hs₀,g,⟨hg,ha⟩,?_⟩
    rintro k ⟨_,hk⟩
    funext i
    exact Subtype.ext ((hk i).unique (ha i) (test_continuous (coords_continuous _) (k i))
      (test_continuous (coords_continuous _) (g i)))
  · rintro ⟨hs₀,g,⟨hg,ha⟩,_⟩
    obtain ⟨f,hf,hs,ht⟩ := (he g).mpr ⟨hs₀,hg⟩
    refine ⟨f,hf,hs,fun i => ?_⟩
    rw [← ht i]
    exact ha i

end Real

section Padic

set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance centralComparisonTopology (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance centralComparisonValuation (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance centralComparisonLocalField (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance centralComparisonCharZero (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance centralComparisonProper (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure]
  {ι : Type*} (d : ι → F.Carrier) [∀ i, Fact (¬ IsSquare (d i))]
  [∀ i, MeasurableSpace (Torus (d i))] [∀ i, BorelSpace (Torus (d i))]
  (dt : ∀ i, Measure (Torus (d i))) [∀ i, (dt i).IsHaarMeasure]
  (ψ : ι → NontrivialAdditiveCharacter F) (t : ι → F.Carrierˣ)


theorem allComparisonTransfers_padic_iff {e : F.Carrier} [Fact (¬ IsSquare e)]
    [MeasurableSpace (Torus e)] [BorelSpace (Torus e)] (de : Measure (Torus e)) [de.IsHaarMeasure]
    (ψ₀ : NontrivialAdditiveCharacter F) (r : F.Carrierˣ)
    (f : SchwartzBruhat (SL(2, F.Carrier))) (φ : genuineSpace e)
    (A : ∀ ρ : (Extension e)ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom) :
    AllComparisonTransfers μ de (residueNormalizedAbsoluteValue F.Carrier)
      (padicLambda e ψ₀) r f φ A ↔ RegularComparisonData φ A (padicTransfer e ψ₀ μ de r f) :=
  transfersComparisonFamily_all_iff (localStatement.1 F.Carrier e).1 _ _ _ _ μ de
    (padicLambda_sq e ψ₀)
    (fun _ hu _ h => (transfers_iff_eq_padicTransfer ψ₀ μ de r hu h f _).mpr rfl)
    (exists_continuousChi_of_totallyDisconnected (localStatement.1 F.Carrier e).1)

theorem exists_padicComparisonFamily_iff_stableSign {ε : ℂ} (hε : ε ^ 2 = 1)
    (f₀ : SchwartzBruhat (SL(2, F.Carrier))) (φ : ∀ i, genuineSpace (d i))
    (A : ∀ i, ∀ ρ : (Extension (d i))ˣ →ₜ* ℂˣ, auxiliarySpace ρ.toMonoidHom) :
    (∃ f : SchwartzBruhat (SL(2, F.Carrier)), HasCentralSign ε f ∧
      SameRegularStableIntegrals μ f f₀ ∧ ∀ i, AllComparisonTransfers μ (dt i)
        (residueNormalizedAbsoluteValue F.Carrier) (padicLambda (d i) (ψ i)) (t i) f (φ i) (A i)) ↔
    HasStableSign μ ε f₀ ∧ ∃! g : ∀ i, SchwartzBruhat (Torus (d i)),
      CentralTraceCompatible d dt (fun i => padicLambda (d i) (ψ i)) t ε (fun i => g i) ∧
      ∀ i, RegularComparisonData (φ i) (A i) (g i) := by
  simp_rw [allComparisonTransfers_padic_iff]
  have he := exists_padicTransfers_iff_stableSign μ d dt ψ t hε f₀
  simp_rw [allPadicTransfers_iff] at he
  constructor
  · rintro ⟨f,hf,hs,ha⟩
    let g : ∀ i, SchwartzBruhat (Torus (d i)) := fun i => padicTransfer (d i) (ψ i) μ (dt i) (t i) f
    obtain ⟨hs₀,hg⟩ := (he g).mp ⟨f,hf,hs,fun _ => rfl⟩
    refine ⟨hs₀,g,⟨hg,ha⟩,?_⟩
    rintro k ⟨_,hk⟩
    funext i
    exact Subtype.ext ((hk i).unique (ha i) (k i).continuous (g i).continuous)
  · rintro ⟨hs₀,g,⟨hg,ha⟩,_⟩
    obtain ⟨f,hf,hs,ht⟩ := (he g).mpr ⟨hs₀,hg⟩
    refine ⟨f,hf,hs,fun i => ?_⟩
    rw [← ht i]
    exact ha i

end Padic

end Langlands.Endoscopy.EllipticSL2
