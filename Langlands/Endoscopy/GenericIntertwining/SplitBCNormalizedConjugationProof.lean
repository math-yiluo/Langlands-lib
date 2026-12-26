import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.ConjugateComparison
import Langlands.Endoscopy.GenericIntertwining.SplitBCLeviTopology
import Langlands.Endoscopy.GenericIntertwining.SplitBCParabolicsFinite
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport
import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasureTransportProof
import Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact
import Langlands.Endoscopy.Classical.SplitBCOpenCellProof

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

universe u v y

theorem splitBCNormalizedConjugation : SplitBCNormalizedConjugationStatement.{u, v, y} := by
  intro p _ F b n c c' ψ μF E C wt pair cont a x K V _ _ π J J' s₀ hread hsplit hKc hKo hx hG
    hadm _ hm hr hm' hr' R R'
  let inst₁ : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M,
      MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
  let inst₂ : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c').M,
      MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
  have b₁ : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M,
      @BorelSpace (WeylQuotient Q.N Q'.N 1) _ (inst₁ Q Q') := fun _ _ => @BorelSpace.mk _ _ _ rfl
  have b₂ : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c').M,
      @BorelSpace (WeylQuotient Q.N Q'.N 1) _ (inst₂ Q Q') := fun _ _ => @BorelSpace.mk _ _ _ rfl
  have hfin : (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c').M).Finite :=
    splitBC_parabolicsWithLevi_finite F c'
  have hcof : ∀ L : OpenSubgroup (SplitBC.standardParabolic (b := b) F c').M,
      ∃ L' : OpenSubgroup (SplitBC.standardParabolic (b := b) F c').M,
        IsCompact (L' : Set (SplitBC.standardParabolic (b := b) F c').M) ∧ L' ≤ L :=
    splitBC_exists_isCompact_openSubgroup_le_levi F c'
  have hH : ∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
      (SplitBC.standardParabolic (b := b) F c).M, ∀ q : Q.P, (q : SplitBC.points b n F.Carrier) ∈ K →
      splitBCBlockValuation F b c (Q.toParabolic.split.projection q) = 1 :=
    parabolicsWithLevi_valuation_projection_eq_one _ _ _ (continuous_splitBCBlockValuation F b c)
      (fun d => ⟨(SplitBC.closedStatement F b n d).1, SplitBC.projectionStatement F b n d⟩) hKc
  have hπ : IsSmooth (x.act π) := by
    intro v
    obtain ⟨O, hO⟩ := hadm.1 v
    exact ⟨O.comap x.levi.symm.toMonoidHom x.levi.symm.continuous,
      fun h => hO ⟨x.levi.symm h, OpenSubgroup.mem_comap.mp h.2⟩⟩
  have hS : ∀ (Q : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M)
      (Q₁ : LeviParabolic (SplitBC.standardParabolic (b := b) F c').M), x.Transports Q Q₁ →
      (Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M ↔
        Q₁ ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c').M) :=
    fun _ _ h => h.mem_parabolicsWithLevi_iff _
  have hμ : ∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ Q' ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ (Q₁ Q₁' : LeviParabolic (SplitBC.standardParabolic (b := b) F c').M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' →
      ∀ (Φ : WeylQuotient Q.N Q'.N 1 → ENNReal) (Φ' : WeylQuotient Q₁.N Q₁'.N 1 → ENNReal),
        (∀ (y : Q'.N) (y' : Q₁'.N), (y' : SplitBC.points b n F.Carrier) = x.rep * y * x.rep⁻¹ →
          Φ (Quotient.mk _ y) = Φ' (Quotient.mk _ y')) →
        ∫⁻ z, Φ z ∂(splitBCArthurMeasure F b n μF Q Q') =
          ∫⁻ z, Φ' z ∂(splitBCArthurMeasure F b n μF Q₁ Q₁') :=
    splitBCArthurMeasureTransport F b n μF c c' a x hread
  have hrr : ∀ s, ∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ Q' ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ (Q₁ Q₁' : LeviParabolic (SplitBC.standardParabolic (b := b) F c').M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' →
      normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M C
          (frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont) s Q Q' =
        normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c').M C
          (frameWeightData (BC.frame F b n) (BC.level b c') (fun i => a.act (wt i))
            (fun β => pair ((weightTransport a).symm β))
            (fun β => cont ((weightTransport a).symm β))) s Q₁ Q₁' := by
    have hfaith : (BC.frame F b n).Faithful :=
      ⟨splitBC_read_injective F, splitBC_read_one F, splitBC_read_mul F⟩
    have hvalid : a.valid (BC.kind b) := by cases b <;> intro h <;> cases h
    exact fun s Q _ Q' _ Q₁ Q₁' h h' => normalizingFactor_frameWeightData_transport _
      (BC.frame F b n) _ _ x a hfaith hvalid hread hsplit C wt pair cont s h h'
  exact SameLeviFamily.conjugates_normalizedValue_of_realizesOn (mD := inst₁) (bD := b₁)
    (mE := inst₂) (bE := b₂) hfin hx hKo hG hH hπ hcof hS
    (fun Q _ => ⟨x.push Q, x.transports_push Q⟩) (fun Q₁ _ => ⟨x.pull Q₁, x.transports_pull Q₁⟩)
    hμ hm hr hm' hr' _ _ hrr s₀

end Langlands.Endoscopy.GenericIntertwining
