import Langlands.Endoscopy.CoTempered.MixedIrreducibleSign
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.HarmonicAnalysis.PadicSelfDualMeasureExistsProof
import Langlands.HarmonicAnalysis.PadicUnitaryAdditiveCharacterExistsProof

/-! # The twisted character of `Î_{ψ₀}` from the signed extension and the terminal sign -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open MeasureTheory BaseChange

universe u t l

namespace MixedOperators

/-- Every finite extension `E` of the `p`-adic field `F` carries an additive character with
a self-dual Haar measure, for the canonical topology of `E`. -/
theorem exists_isSelfDual {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) :
    ∃ (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
      CommonClosureSpectral.IsSelfDual F E ψ μ := by
  obtain ⟨ψ⟩ := HarmonicAnalysis.padicUnitaryAdditiveCharacterExists
    (E.asPadicField (p := p)) (fieldData F E)
  obtain ⟨_, h⟩ := HarmonicAnalysis.padicSelfDualMeasureExists
    (E.asPadicField (p := p)) (fieldData F E)
  obtain ⟨μ, hμ⟩ := h ψ
  exact ⟨ψ, μ, hμ⟩

/-- The sign of a family is a square root of `1`. -/
theorem sign_mul_sign {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) {n : ℕ} {d : Fin n → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) :
    MixedCross.sign lift X * MixedCross.sign lift X = 1 := by
  unfold MixedCross.sign
  rw [← mul_pow]
  norm_num

end MixedOperators

/-- The twisted character identity on `Î_{ψ₀}` from the signed extension, the row of the
mixed block and its terminal sign: the signed operator multiplied by the sign of the family. -/
theorem mixedHatTraceReduction : MixedHatTraceReductionStatement.{u,t,l} := by
  intro hS hR hB p _ F E lift hbase d X k ε hpar hX hd σ hσ hc hlift ψW hψW c hcf
    tgt sub base h₃ h₀
  obtain ⟨ψ, μ, hμ⟩ := MixedOperators.exists_isSelfDual F E
  obtain ⟨src⟩ := hR lift hbase X (fun j => ⟨ε, hpar j⟩)
    (Finset.sum_pos (fun j _ => hd j) Finset.univ_nonempty) σ hσ hc hlift ψW hψW c hcf
  have hT := hB lift hbase X k hpar hX hd σ hσ hc hlift ψW hψW c hcf src tgt
  obtain ⟨ext, ⟨s⟩⟩ := hS lift hbase ψ μ hμ X k hpar hX hd σ hσ hc hlift ψW hψW c hcf
    tgt sub base h₃ h₀ src _ hT
  let := (fieldData F E).topology
  let := (fieldData F E).valuativeRel
  let := (fieldData F E).localField
  let := (fieldData F E).generalLinearTopologicalGroup (∑ j, d j)
  let := (fieldData F E).generalLinearT2Space (∑ j, d j)
  let := (fieldData F E).generalLinearLocallyCompactSpace (∑ j, d j)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E.field (∑ j, d j)
  let := borel (GeneralLinear (∑ j, d j) E.field)
  let : BorelSpace (GeneralLinear (∑ j, d j) E.field) := ⟨rfl⟩
  have hr := MixedOperators.sign_mul_sign lift X
  refine ⟨MixedCross.sign lift X • s.signed, fun g x => ?_, fun hI hδ hπ μG _ => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, s.twists, map_smul]
  · rw [twistedDistribution_smul, twistedDistribution_shortExact μG hδ hI hπ ext.j ext.q
      ext.inj ext.surj ext.exactness (MixedCross.sign lift X • sub.action.toLinearMap) s.signed
      (MixedCross.sign lift X • tgt.action.toLinearMap) ?_ ?_]
    · rw [twistedDistribution_smul, twistedDistribution_smul, smul_add, smul_smul, smul_smul,
        hr, one_smul, one_smul]
    · refine LinearMap.ext fun x => ?_
      change s.signed (ext.j x) = ext.j ((MixedCross.sign lift X • sub.action.toLinearMap) x)
      rw [s.sub, LinearMap.smul_apply, map_smul]
      all_goals rfl
    · refine LinearMap.ext fun x => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply]
      exact s.quot x

end Langlands.Endoscopy.CoTempered
