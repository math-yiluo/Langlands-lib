import Langlands.Endoscopy.Tempered.CriticalProperStatement
import Langlands.Stabilization.StandardModel.LevelComparisonProof
import Langlands.Stabilization.StandardModel.LevelSumsProof
import Langlands.Stabilization.StandardModel.WeylRegroupingProof
import Langlands.Stabilization.StandardModel.EndoscopicRegroupingProof
import Langlands.Stabilization.StandardModel.FibreComparisonProof
import Langlands.Stabilization.StandardModel.SigmaApplicationProof

/-! # Restoring the principal prediction in the proper expansion -/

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
open LevelComparison

open Filter
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global
open Spectral.AdelicTwist.Stability
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram

set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
universe r u v w z b p₁ p₂ p₃

private theorem sum_with_principal {E : Type} (U : Finset E) (iota val : E → ℂ) (s : ℂ) :
    (∑ e ∈ insert none (U.image some), e.elim 1 iota * e.elim s val) =
      s + ∑ e ∈ U, iota e * val e := by
  rw [Finset.sum_insert (by simp), Finset.sum_image (by exact Option.some_injective _ |>.injOn)]
  simp

private theorem replace_principal {E : Type} (val : E → ℂ) (s m : ℂ) :
    LevelSums.replace (fun e : Option E => e.elim s val) none m = fun e => e.elim m val := by
  funext e
  cases e <;> simp [LevelSums.replace]

theorem criticalProper : CriticalProperStatement.{r,u,v,w,z,b,p₁,p₂,p₃} := by
  intro hr hl F _ _ E _ _ _ C n X Φ Idx A D _ _ K ram I T S B P N d O Y Z R Q h φ J M j
    G q t c ht U _ _ a value dist
  have atParam := Y.at_parameter Q h hr hl φ j
  have formulas (f : J.system.Test j.val) (V) (hv : G.X.V ⊆ V) (fV : G.X.Level V)
      (g : U.B.Tests) (hf : includeLevel fV = ⟨f.val, f.property.1⟩) (hg : U.B.Matching V fV g) :
      let δ := a.discrete.level V hv
      dist.invariant f - dist.zeroR f = a.H.remainder δ (δ.fibre (q ∘ classOf) t c) fV ∧
      dist.invariant f - dist.zeroS f = (∑ e ∈ U.B.active V, U.B.iota e * value g e) + M j f := by
    have inv : dist.invariant f = Φ.form q G.invariant φ (includeLevel fV) := by rw [hf]; rfl
    have tr : dist.zeroR f = J.traceForm φ (Y.traceable Q h t c) j (includeLevel fV) := by
      exact (atParam.1 ⟨f.val, f.property.1⟩).2.symm.trans
        (congrArg (J.traceForm φ (Y.traceable Q h t c) j) hf.symm)
    have st : dist.zeroS f = Φ.form q G.stable φ (includeLevel fV) - M j f := by rw [hf]; rfl
    have eq := atParam.2.2.2.2 V hv fV
    constructor
    · rw [inv, tr, eq.1, add_sub_cancel_left]
    · rw [inv, st, eq.1, (eq.2 g hg).1, sub_sub_eq_add_sub, add_sub_right_comm,
        add_sub_cancel_left]
  constructor
  · constructor
    · intro same f
      obtain ⟨V, hv, fV, hf⟩ := ((eventually_ge_atTop G.X.V).and
        (G.X.eventually_atLevel heckeLevels ⟨f.val, f.property.1⟩)).exists
      obtain ⟨g, hg⟩ := U.B.exists_levelMatching U.admissible hv fV
      let g₀ : U.B.Tests := fun e => includeLevel (g e)
      have hmatch : U.B.Matching V fV g₀ := fun e _ => hg e
      have eq := formulas f V hv fV g₀ hf hmatch
      exact ⟨V, hv, fV, g₀, hf, hmatch, eq.1.symm.trans ((congrArg (dist.invariant f - ·)
        (congrFun same f)).trans eq.2)⟩
    · intro proper
      funext f
      obtain ⟨V, hv, fV, g, hf, hg, same⟩ := proper f
      have eq := formulas f V hv fV g hf hg
      exact sub_right_injective (eq.1.trans (same.trans eq.2.symm))
  intro hs ha σ Ac R₀ _ ψ p L W H₀ S₀ sign identities coeff regroup
  suffices grouped : Grouped L hs ha σ dist (classicalConstant H₀ ψ.Components) W from
    ⟨grouped, fun desc => ⟨identities, coeff, fibreComparison.2 sigmaApplication hs ha σ L dist
      _ W grouped desc⟩⟩
  suffices pair : ∀ f : J.system.Test j.val,
      let k : ℝ := classicalConstant H₀ ψ.Components
      dist.invariant f - dist.zeroR f = (k : ℂ) * ∑ x : S₀, sign x *
        spectral (W.weyl x) (fun y => W.op x y f) ∧
      dist.invariant f - dist.zeroS f = (k : ℂ) * ∑ x : S₀, sign x *
        endoscopic σ.constants L.barred.group (W.reps x) (fun y => W.endo x y f) from
    ⟨fun f => (pair f).1, fun f => (pair f).2⟩
  intro f
  obtain ⟨V, good, hv, fV, hf⟩ := ((regroup f).and_eventually ((eventually_ge_atTop G.X.V).and
      (G.X.eventually_atLevel heckeLevels ⟨f.val, f.property.1⟩))).exists
  obtain ⟨g, hg⟩ := U.B.exists_levelMatching U.admissible hv fV
  let g₀ : U.B.Tests := fun e => includeLevel (g e)
  have eq := formulas f V hv fV g₀ hf (fun e _ => hg e)
  obtain ⟨⟨reg⟩, ellipse⟩ := good hv fV hf
  obtain ⟨ell⟩ := ellipse g hg
  let δ := a.discrete.level V hv
  have applyLevel := (levelComparison.{p₁,p₂,p₃,0,0,0,0,b,0,0} levelSums weylRegrouping
    endoscopicRegrouping).1 a.H δ (δ.fibre (q ∘ classOf) t c) fV L W f hs ha σ H₀
      (insert none ((U.B.active V).image some)) (fun e => e.elim 1 U.B.iota)
      (fun e => e.elim 0 (value g₀)) none 0 (M j f) (Finset.mem_insert_self ..) rfl rfl reg
  rw [replace_principal] at applyLevel
  obtain ⟨op, endo⟩ := applyLevel ell
  rw [sum_with_principal, zero_add, sub_zero] at endo
  exact ⟨eq.1.trans op, eq.2.trans endo⟩

end Langlands.Endoscopy.Tempered
