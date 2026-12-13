import Langlands.Covering.KazhdanPatterson.KPCoverReducedLocalValue
import Langlands.Covering.KazhdanPatterson.KPCharacterSemisimpleGlobalization
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.BaseChange.RegularCyclicBasis
import Langlands.BaseChange.TwistedCharacter.SemisimpleAdjoint

/-! # Character values over the regular semisimple locus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange HarmonicAnalysis JacquetLanglands MeasureTheory Measure Set Function
  Module _root_.Polynomial
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

section Matrix

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} (g : GeneralLinear n F)

local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "α" => unitConjugationAlgEquiv (F := F) g
local notation "S" => adjointFixedAlgebra α

/-- Conjugation by a regular semisimple matrix is semisimple, and the fixed
algebra has no nonzero nilpotents. -/
theorem regularSemisimple_fixedAlgebra (hg : IsRegularSemisimple g) :
    Module.End.IsSemisimple (α).toLinearMap ∧ ∀ x : S, IsNilpotent x → x = 0 := by
  let e : Mat ≃ₐ[F] End F (Fin n → F) := Matrix.toLinAlgEquiv'
  let u := Units.map e.toMonoidHom g
  let T := ((u.mulLeftLinearEquiv F _).trans (u⁻¹.mulRightLinearEquiv F)).toLinearMap
  have hu : Module.End.IsSemisimple u.val := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (show g.val.charpoly.Separable from hg).squarefree
    change aeval (e g.val) g.val.charpoly = 0
    rw [aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero]
  have he : e.toLinearEquiv.toLinearMap ∘ₗ (α).toLinearMap = T ∘ₗ e.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro x
    change e (g.val * x * (g⁻¹ : GeneralLinear n F).val) =
      u.val * e x * (u⁻¹ : (End F (Fin n → F))ˣ).val
    rw [map_mul, map_mul, ← map_inv]
    rfl
  have hs : Module.End.IsSemisimple (α).toLinearMap :=
    (LinearEquiv.isSemisimple_iff _ T e.toLinearEquiv he).mpr (isSemisimple_conjugationOnEnd u hu)
  refine ⟨hs, fun x hx => ?_⟩
  have hc (z : S) : Commute z.val g.val := by
    have h : g.val * z.val * (g⁻¹ : GeneralLinear n F).val = z.val := z.property
    exact (show z.val * g.val = g.val * z.val by
      simpa only [mul_assoc, Units.inv_mul, mul_one] using congrArg (· * g.val) h.symm)
  obtain ⟨v, hv⟩ := regularCyclicBasis F n g.val hg
  apply (adjointFixedTracePairing_nondegenerate α hs).1 x
  intro y
  have hxy := commute_of_commute_cyclicBasisMatrix hv (hc x) (hc y)
  have hn : IsNilpotent (x.val * y.val) := by
    obtain ⟨m, hm⟩ := hx.map (S).val
    exact ⟨m, by rw [hxy.mul_pow, show x.val ^ m = 0 from hm, zero_mul]⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (hn.map (Algebra.lmul F Mat))).eq_zero

end Matrix

universe w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))

/-- Character values for all Haar measures at every lift of a regular semisimple matrix. -/
def HasCoverRegularValues : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ σ.Extension V)
    (hπ : IsAdmissible π), π.IsIrreducible → ∀ s : σ.Extension, IsRegularSemisimple (projection σ s) →
      ∃ c : ℂ, HasCharacterValue π hπ s c

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coverRegularValues (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    HasCoverRegularValues.{w} σ D := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  intro V _ _ π hπ hirr s hs
  let Mat := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → F))
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  let : CompactOpenExhaustion Mat := compactOpenExhaustion_of_finiteDimensional F Mat
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  let ν : Measure σ.Extension := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure σ.Extension).IsHaarMeasure
  let : ν.IsMulRightInvariant :=
    Haar.isMulRightInvariant_of_modularCharacter_eq_one (kpCover_modularCharacter σ D hn) ν
  obtain ⟨L⟩ := exists_coverExponentialChart (F := F) σ D hn hA
  obtain ⟨hss, hred⟩ := regularSemisimple_fixedAlgebra (projection σ s) hs
  obtain ⟨c, U, hU, hsU, hval⟩ := coverReducedLocalValue (F := F) (s := s) L ν π hπ hirr hss hred
  have hθ : IsCharacterDensityOn π hπ (fun _ => c) U := by
    refine isCharacterDensityOn_of_oneHaar ν ((locallyIntegrable_const c).locallyIntegrableOn U) ?_
    intro f hf
    rw [hval f hf, integral_mul_const, mul_comm]
  exact ⟨c, hθ.hasCharacterValue hU hsU (Filter.Eventually.of_forall fun _ => rfl)⟩

end Langlands.KazhdanPatterson
