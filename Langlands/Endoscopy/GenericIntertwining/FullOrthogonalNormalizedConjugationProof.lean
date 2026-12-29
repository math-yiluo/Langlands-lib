import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalArthurMeasureTransportProof
import Langlands.Endoscopy.GenericIntertwining.ConjugateComparison
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviFinite
import Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact
import Langlands.Endoscopy.Classical.TitsEvenFullParabolicTopology
import Langlands.Endoscopy.Classical.EvenFullLevi
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport
import Langlands.Endoscopy.Classical.TitsEvenFullGeometryProof

/-! # Conjugation of Arthur's normalized operators for `O_{2m+2}` -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame fullLevel
  stableFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open MeasureTheory
open scoped ENNReal
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y

theorem fullOrthogonalNormalizedConjugation_of_measureTransport
    (hmt : FullOrthogonalArthurMeasureTransportStatement.{u, w}) :
    FullOrthogonalNormalizedConjugationStatement.{u, v, w, y} := by
  intro hf p _ F m d s t ψ μF E C L _ _ _ ρ hρ wt pair cont a x K V _ _ π J J' z₀
    hread hsplit hKc hKo hxK hG hadm hirr hm hr hm' hr'
  let inst₁ : ∀ Q Q' : LeviParabolic (fullParabolic hf F s).M,
      MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
  have b₁ : ∀ Q Q' : LeviParabolic (fullParabolic hf F s).M, @BorelSpace _ _ (inst₁ Q Q') :=
    fun _ _ => @BorelSpace.mk _ _ _ rfl
  let inst₂ : ∀ Q Q' : LeviParabolic (fullParabolic hf F t).M,
      MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
  have b₂ : ∀ Q Q' : LeviParabolic (fullParabolic hf F t).M, @BorelSpace _ _ (inst₂ Q Q') :=
    fun _ _ => @BorelSpace.mk _ _ _ rfl
  have hπ : IsSmooth (x.act π) := by
    intro v
    obtain ⟨O, hO⟩ := hadm.1 v
    exact ⟨O.comap x.levi.symm.toMonoidHom x.levi.symm.continuous,
      fun h => hO ⟨x.levi.symm h, OpenSubgroup.mem_comap.mp h.2⟩⟩
  have hH : ∀ Q ∈ parabolicsWithLevi (fun e => fullParabolic hf F e) (fullParabolic hf F s).M,
      ∀ q : Q.P, (q : fullPoints m d) ∈ K →
        fullOrthogonalBlockValuation hf F s (Q.toParabolic.split.projection q) = 1 :=
    parabolicsWithLevi_valuation_projection_eq_one (fun e => fullParabolic hf F e)
      (fullParabolic hf F s).M (fullOrthogonalBlockValuation hf F s)
      (BlockValuation.continuous_ofComap _ _ (isOpen_ker_canonicalOrdUnits F) _
        ((continuous_const.mul continuous_subtype_val).mul continuous_const))
      (fun e => ⟨ClassicalTits.Even.isClosed_fullP F e,
        ClassicalTits.Even.continuous_fullParabolic_projection F hf e⟩) hKc
  have hA : (fullFrame m d ρ hρ).Faithful :=
    (ClassicalTits.Even.fullGeometry F m d L ρ hρ s (fullParabolic hf F s) rfl).1.1
  have hcof : ∀ L : OpenSubgroup (fullParabolic hf F t).M, ∃ L' : OpenSubgroup
      (fullParabolic hf F t).M, IsCompact (L' : Set (fullParabolic hf F t).M) ∧ L' ≤ L :=
    Langlands.Plancherel.StandardIntertwining.compactCofinal
      (ClassicalTits.Even.isClosed_fullM (F := F) t)
  exact SameLeviFamily.conjugates_normalizedValue_of_realizesOn
    (parabolicsWithLevi_fullParabolic_finite hf F L ρ hρ t)
    hxK hKo hG hH hπ hcof
    (fun _ _ h => h.mem_parabolicsWithLevi_iff _)
    (fun Q _ => ⟨x.push Q, x.transports_push Q⟩)
    (fun Q₁ _ => ⟨x.pull Q₁, x.transports_pull Q₁⟩)
    (mD := inst₁) (bD := b₁) (mE := inst₂) (bE := b₂)
    (fun Q hQ Q' hQ' R R' h h' Φ Φ' hΦ =>
      hmt hf F m d μF L ρ hρ s t a x hread Q hQ Q' hQ' R R' h h' Φ Φ' hΦ)
    hm hr hm' hr' _ _ (fun z Q _ Q' _ Q₁ Q₁' h h' =>
      normalizingFactor_frameWeightData_transport (fun e => fullParabolic hf F e)
        (fullFrame m d ρ hρ) (fullLevel s ρ) (fullLevel t ρ) x a hA (fun h => by cases h) hread
        hsplit C wt pair cont z h h') z₀

/-- Proof of `FullOrthogonalNormalizedConjugationStatement`. -/
theorem fullOrthogonalNormalizedConjugation :
    FullOrthogonalNormalizedConjugationStatement.{u, v, w, y} :=
  fullOrthogonalNormalizedConjugation_of_measureTransport
    fullOrthogonalArthurMeasureTransport.{u, w}

end Langlands.Endoscopy.GenericIntertwining
