import Langlands.Endoscopy.Tempered.CriticalSitesStatement
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent
import Langlands.Endoscopy.SimultaneousTransfer.LocalRowComparison
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.StandardModel.CriticalCoefficientsProof
import Langlands.Stabilization.StandardModel.FinitePlaceProductProof
import Langlands.Stabilization.Global.SimpleGlobalProof
import Langlands.Stabilization.Global.SimpleFiniteProof
import Langlands.Stabilization.Global.SimpleLeviProof
import Langlands.Stabilization.Global.SimpleCoordinateProof
import Langlands.Stabilization.Global.SimpleInfinityProof
import Langlands.Stabilization.Global.BlockLiftingProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.Global.FiniteSlicesProof
import Langlands.Stabilization.Global.HeckeLevelsProof
import Langlands.Stabilization.Global.RestrictedHeckeProof
import Langlands.Stabilization.Global.HeckeAssemblyProof
import Langlands.Stabilization.Global.CompatibleFamilyProof
import Langlands.Stabilization.Global.HeckeFamilyProof
import Langlands.Stabilization.Global.HeckePartitionProof
import Langlands.Stabilization.Global.KappaOrdersProof

/-! # The common site inputs from the ordinary spectra and local transfer models -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral Coefficient
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global
open Spectral.AdelicTwist.Stability HeckeDiagram
open Langlands.CompactIwasawa

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
universe r u v w z b z₁
open Langlands.Endoscopy.SimultaneousTransfer

theorem criticalSites : CriticalSitesStatement.{r,u,v,w,z,b,z₁} := by
  intro hi F _ _ E _ _ _ C n X Φ Idx A D _ _ K ram I T S B P N d O U Y Z R Q J ho hK hm
  let _ := Z.affine
  let _ := Z.finiteType
  have hs : P.system.SymmetricTransfer J.σ := Q.symmetric
  refine ⟨U.admissible, hs, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Z.simple
    · exact (Z.ordinary ⟨j, hj⟩).central
    · exact ho j hj
  · let A₀ := J.framesOfMaximalCompact hK (fun e => (Z.ordinary e).commonNorms) hm
    exact ⟨A₀.resolutions, fun t c => A₀.spectralBounds t c⟩
  · intro e t c
    exact (((Z.ordinary e).partition_of_spherical heckePartition
      (Q.model e).spherical).2 (P.system.M e.val).T.transfer.val).cover t c
  · intro e D₀ hii hf
    obtain ⟨f, hf₁, _⟩ := hi X.D U.model.induction.hG U.chart.central D₀.M.joint X.D.Kf le_rfl
    have hn : f.val 1 ≠ 0 := hf₁ ▸ one_ne_zero
    have L : SimpleGlobalLemmas.{0,0,b,z₁,0,0} :=
      ⟨simpleFinite, simpleLevi, simpleCoordinate, leviSemisimpleDescent, localRowComparison,
       simpleInfinity, blockLifting, placeTests, finiteSlices, finitePlaceProduct, heckeLevels,
       restrictedHecke, heckeAssembly, familyProjection, heckeFamily⟩
    obtain ⟨h, s, _⟩ := simpleGlobal L J U.admissible hs e D₀ ⟨f, hn⟩ hii hf
    exact ⟨h, s⟩
  · intro e Ac ha
    have h := criticalCoefficients.{0,0} kerOneFacts kappaOrders Ac ha
    have hw : P.system.iota e.val = (arthurCoefficient Ac : ℂ) := by
      change (HeckeCentre.weight (J.datum e.val) P.modelOrder : ℂ) = _
      unfold HeckeCentre.weight arthurCoefficient
      rw [h.1.2.2.1, mul_one, P.order_eq]
    refine ⟨hw, fun hO => ?_⟩
    rw [hw, (h.2.2.2.2.2 hO).1]
    norm_num

end Langlands.Endoscopy.Tempered
