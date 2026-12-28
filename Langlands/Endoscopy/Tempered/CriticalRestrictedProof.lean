import Langlands.Endoscopy.Tempered.CriticalRestrictedStatement
import Langlands.Stabilization.StandardModel.CriticalComponentsProof
import Langlands.Stabilization.StandardModel.ComponentSignsProof
import Langlands.Stabilization.StandardModel.TorusEllipticProof
import Langlands.Stabilization.StandardModel.PureTwoPlaceProof
import Langlands.Stabilization.StandardModel.PureComponentFormsProof
import Langlands.Stabilization.StandardModel.RestrictedProductFormsProof
import Langlands.Stabilization.StandardModel.ComponentFormsProof
import Langlands.Stabilization.StandardModel.ParameterImageProof
import Langlands.Endoscopy.Tempered.CriticalStepProof
import Langlands.Endoscopy.Tempered.CriticalGlobalProof
import Langlands.Endoscopy.Tempered.CriticalPairsProof
import Langlands.Endoscopy.Tempered.CriticalLabelsProof
import Langlands.Endoscopy.Tempered.CriticalFormsProof
import Langlands.Endoscopy.Tempered.CriticalReadoutProof
import Langlands.Endoscopy.Tempered.CriticalDegreeProof
import Langlands.Endoscopy.Tempered.MokSignsProof
import Langlands.Endoscopy.Tempered.CriticalOriginProof
import Langlands.Endoscopy.Tempered.CriticalFiniteProof
import Langlands.Endoscopy.Tempered.WeakGlobalizationProof
import Langlands.Endoscopy.Tempered.StandardRowProof
import Langlands.Endoscopy.Tempered.PacketSignsProof
import Langlands.Endoscopy.Tempered.FiniteWeakProof
import Langlands.Endoscopy.Tempered.CriticalRegularProof
import Langlands.Endoscopy.Tempered.CriticalSpectralProof
import Langlands.Endoscopy.Tempered.CriticalKernelProof
import Langlands.Endoscopy.Tempered.CriticalRealizationProof
import Langlands.Endoscopy.Tempered.CriticalWeightsProof
import Langlands.Stabilization.StandardModel.BarredWeightsProof
import Langlands.Stabilization.StandardModel.CriticalCoefficientsProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Stabilization.Global.KappaOrdersProof
import Langlands.Stabilization.StandardModel.PlaneWeightsProof
import Langlands.Stabilization.StandardModel.PlaneBlocksProof
import Langlands.Stabilization.StandardModel.WeylWeightsProof
import Langlands.Stabilization.StandardModel.RankOneProof
import Langlands.Stabilization.Global.FiniteSlicesProof
import Langlands.Stabilization.Global.InfiniteSlicesProof
import Langlands.Stabilization.Global.PlaceTestsProof
import Langlands.Stabilization.StandardModel.FamilyPlaceProof
import Langlands.Stabilization.StandardModel.CriticalPlaceProof
import Langlands.Stabilization.StandardModel.TwoPlaceProductProof
import Langlands.Stabilization.StandardModel.LiftedPacketProof
import Langlands.Stabilization.StandardModel.CriticalBalanceProof
import Langlands.Stabilization.StandardModel.EllipticFamiliesProof
import Langlands.Endoscopy.Tempered.CriticalProductionProof
import Langlands.Endoscopy.Tempered.CriticalSingletonProof
import Langlands.Endoscopy.Tempered.CriticalDoubleProof
import Langlands.Endoscopy.Tempered.CriticalExceptionalProof
import Langlands.Stabilization.StandardModel.ExceptionalExpansionProof
import Langlands.Stabilization.StandardModel.ExceptionalFamiliesProof
import Langlands.Stabilization.StandardModel.ExceptionalLeviProof
import Langlands.Stabilization.StandardModel.DoubledFamiliesProof
import Langlands.Stabilization.Global.HeckeProductBlocksProof

/-! # Assembly on the same local table and projected distributions -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification WeakGlobalization
open Langlands.Stabilization.StandardModel MeasureTheory HarmonicAnalysis

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n M Z T Q U₁ V₁
universe j l q L J₀ α β γ δ ε η j' v' j₁ b₁ h₁ z₁ e₁

open Langlands.Stabilization Langlands.Stabilization.Global
universe y d₁ a₁ b₂ c₁ y₁ n₁ g₁

set_option maxHeartbeats 7000000 in
theorem criticalRestricted :
    CriticalRestrictedStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,Z,T,Q,U₁,V₁,
      j,l,q,L,J₀,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁} := by
  intro familyHecke familyCofinal hs ha σ probes rows F _ _ A 𝒜 late spectral H₀ supply
  have facts : CriticalFamilyLemmas.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,Z,T,Q,y,M,d₁,a₁,b₂,c₁,y₁,n₁,g₁} :=
    ⟨criticalKernel, criticalRealization, criticalWeights, standardRow, barredWeights,
      criticalCoefficients, Coefficient.kerOneFacts, kappaOrders, planeWeights, criticalComponents,
      componentSigns, torusElliptic, planeBlocks, mokSigns, weylWeights, StandardModel.rankOne,
      componentForms, parameterImage, finiteSlices, infiniteSlices, placeTests, familyHecke,
      probes, familyCofinal, rows, familyPlace, criticalPlace, twoPlaceProduct, liftedPacket,
      criticalBalance, ellipticFamilies⟩
  have inputs : CriticalComparisonLemmas.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,Z,T,Q,y,M,d₁,a₁,b₂,c₁,y₁,n₁,g₁} :=
    ⟨facts, criticalRegular, criticalSingleton, criticalDouble, criticalExceptional, criticalSpectral,
      criticalLabels, doubledFamilies, exceptionalExpansion, exceptionalLevi, exceptionalFamilies,
      heckeProductBlocks⟩
  have production := criticalProduction inputs hs ha σ A 𝒜 spectral H₀.degree supply
  intro C H heq below
  have sources := criticalGlobal criticalForms criticalComponents componentSigns torusElliptic
    mokSigns pureTwoPlace pureComponentForms restrictedProductForms componentForms parameterImage
    componentSigns hs ha A 𝒜 spectral H₀.degree production
  have early := criticalStep criticalPairs criticalLabels criticalReadout criticalComponents
    componentSigns torusElliptic criticalDegree A 𝒜 late spectral H₀ sources H heq below
  exact ⟨early, criticalFinite.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    M,M,Z,T,Q,j,l,q,L,J₀,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁}
    criticalOrigin weakGlobalization standardRow packetSigns finiteWeak A 𝒜 late spectral H early⟩

end Langlands.Endoscopy.Tempered
