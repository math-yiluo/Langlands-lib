import Langlands.Endoscopy.Tempered.CriticalPairingStatement
import Langlands.Endoscopy.Tempered.CriticalSimpleProof
import Langlands.Endoscopy.Tempered.CriticalSwapProof

/-! # Preparing both orientations of the two-site comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Generic Parameter Parameter.GlobalGL Data
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open StandardModel.ParameterImage Langlands.Stabilization.Global
open Langlands.Global Langlands.Analysis.OperatorIdeals

universe B
universe V₁ t l z y d₁ a₁ b₁ c₁ y₁ n₁ g₁
open MokComponents Coefficient TwistedBalance CriticalBalance EllipticFamilies
open FamilyCompanion ExceptionalExpansion
open Langlands.Archimedean
open Langlands.Endoscopy.Classification
open scoped NumberField
open CriticalTrace Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
universe b₂ z₂ uχ

/-- The same calculation also supplies `Half` for a single member of
the cover in the multiblock comparison. -/
theorem CriticalTrace.twistOfSwaps
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (b : J.simple)
    (Ac : Coefficient.GlobalData F (J.datum b.val)) (gl : ClassicalGLTwist N)
    (sw : Swaps (J.datum b.val)) : StandardModel.SimpleTwist Ac ∧ CriticalTrace.Half J b := by
  obtain ⟨hz, ho⟩ := criticalSwap _ sw
  let := ho
  have ht := criticalSimple Ac gl hz inferInstance
  exact ⟨ht, ⟨Ac, ht⟩, ho⟩

theorem criticalPairing :
    CriticalPairingStatement.{B,V₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂,uχ} := by
  intro hs ha F _ _ K _ _ _ A n Z Idx H D C' V₀ _ _ N a₀ J φ tests e v R _ Rv _
    ψ ψv p pv q X Xv Q unitary Ω _ χ j U₀ C Ac Av he hv ne mok arthur ge gv be bv
    spectrum labels rank conn geometry
  have ce := (C.mem e).mp he
  have cv := (C.mem v).mp hv
  have data : StandardModel.SimpleTwist Ac ∧ StandardModel.SimpleTwist Av ∧
      InnerLifts ψ ∧ InnerLifts ψv ∧ (unitary → ∀ b ∈ U₀, CriticalTrace.Half J b) := by
    by_cases hu : unitary
    · obtain ⟨gl, se, sv⟩ := mok hu
      obtain ⟨ae, he'⟩ := twistOfSwaps J e Ac gl se
      obtain ⟨av, hv'⟩ := twistOfSwaps J v Av gl sv
      refine ⟨ae, av, Or.inl he'.2, Or.inl hv'.2, fun _ b hb => ?_⟩
      rw [C.pair e v ne ce cv, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact he'
      · exact hv'
    · obtain ⟨ae, av, ie, iv⟩ := arthur hu
      exact ⟨ae, av, ie, iv, fun h => (hu h).elim⟩
  obtain ⟨ae, av, ie, iv, half⟩ := data
  exact ⟨spectrum, labels, Ac, Av, ae, av, ie, iv, rank, conn, ne, ⟨ge, ce⟩, ⟨gv, cv⟩,
    fun _ _ => trivial, be, bv, U₀, C.covers (D.t φ), half, geometry⟩

end Langlands.Endoscopy.Tempered
