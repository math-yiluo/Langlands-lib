import Langlands.Endoscopy.Tempered.CriticalOrientationsStatement
import Langlands.Endoscopy.Tempered.CriticalPairingProof
import Langlands.Stabilization.Coefficient.OuterProof

/-! # Coefficient data and predictions for paired comparisons -/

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
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability
open Spectral.Theorem HeckeRealization
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram CriticalBalance
open Langlands.CompactIwasawa
open Langlands.Endoscopy.Classification WeakGlobalization HarmonicAnalysis

universe B V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁ t l z y d₁ a₁ b₁ c₁ y₁ n₁ g₁ b₂ z₂ uχ
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

open CriticalTrace FamilyCompanion ExceptionalExpansion Langlands.Archimedean
open Langlands.Global.AdelicFunctoriality

universe u v w i g r o a I K O x S U c G V f h s b W Y k R d m n

/-- The predicate controlling the support of `predict` holds in both
singleton branches. -/
theorem CriticalRow.paired_mult {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (hp : (E.regime = .regular ∧ Fintype.card E.index = 1) ∨ E.Single) :
    ∀ a, E.L.mult a = 2 := by
  have single : Fintype.card E.index = 1 := hp.elim And.right And.right
  have pattern := E.pattern
  have some : ∃ a, E.L.mult a = 2 := by
    rcases hp with ⟨hr, _⟩ | ⟨hd, _⟩
    · rw [hr] at pattern
      exact pattern.1
    · rw [hd] at pattern
      obtain ⟨a, _, ha, _⟩ := pattern
      exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := some
  obtain ⟨i, all⟩ := Fintype.card_eq_one_iff.mp single
  intro b
  rw [(all b).trans (all a).symm]
  exact ha

theorem criticalOrientations :
    CriticalOrientationsStatement.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,t,l,z,y,d₁,a₁,b₁,c₁,y₁,n₁,g₁,b₂,z₂,uχ} := by
  intro F _ _ E _ _ _ C n X₀ Φ Idx A D _ _ K ram I T S B P N d O Y Z R₀ Q₀ h φ hs ha σ
    J e v R _ Rv _ ψ ψv p pv q X Xv Q unitary Ω _ χ j U₀ cov double M M₀ tests
    orientation ne hd two mok arthur ge gv be bv spectrum labels rank conn geometry
  have mem : e ∈ U₀ ∧ v ∈ U₀ := by
    rcases orientation with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact ⟨cov.here, (cov.mem _).mpr hc⟩
    · exact ⟨(cov.mem _).mpr hc, cov.here⟩
  have gl : ClassicalGLTwist B.L := by
    have model := P.model
    rw [two] at model
    cases model with
    | split m pos f cont lifts twist => exact ⟨m, pos, .inl ⟨f, cont, lifts, twist⟩⟩
    | quadratic m pos H idx f cont lifts twist =>
        exact ⟨m, pos, .inr ⟨H, idx, f, cont, lifts, twist⟩⟩
  let coeff (b : J.simple) : Coefficient.GlobalData F (J.datum b.val) :=
    let A := B.globalData b.val
    ⟨A.elliptic, (B.datum b.val).isCocycle, A.projection, A.continuous, A.dense,
      A.G, A.H, A.pull, A.twist, A.θ, A.descends, A.semisimple⟩
  have fin (b : J.simple) : Finite (J.datum b.val).Out :=
    (outerFinite (J.datum b.val) (P.cartan b.val)).1
  have ext : predict J U₀ j double M = M₀ := by
    funext b
    by_cases hb : b ∈ U₀ <;> simp [predict, M₀, hb, hd]
  rw [ext]
  refine criticalPairing hs ha J φ tests e v X Xv Q unitary χ j U₀ cov (coeff e) (coeff v)
    mem.1 mem.2 ne ?_ ?_ ge gv be bv spectrum labels rank conn geometry
  · intro hu
    obtain ⟨⟨m, f, cont, twist⟩, se, sv⟩ := mok hu
    exact ⟨gl, swapsOfSquare _ f (UnitaryExtension.theta m) cont twist se,
      swapsOfSquare _ f (UnitaryExtension.theta m) cont twist sv⟩
  · intro hu
    obtain ⟨ce, cv, inner⟩ := arthur hu
    exact ⟨criticalSimple (coeff e) gl ce (fin e), criticalSimple (coeff v) gl cv (fin v), inner⟩

end Langlands.Endoscopy.Tempered
