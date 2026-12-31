import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleAssembly

/-! # Assembling the original simple spectra after twisted comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 7000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
universe r u v w q t z k i p b m y v' p' r' g' d' w' m' n'
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} (G : HeckeSimple F E C n)
  (D₀ : HeckeDiscrete G.X)
  (dec : ({ G with D := D₀ } : HeckeSimple F E C n).Decomposition)
  (sel : ∀ ψ, G.selected ψ = D₀.parts G.T.transfer.val (G.P.t ψ) (G.P.c ψ))

include dec sel in
private theorem original (O : LinearParameters C n → OccurrenceModel.{v',p',r',g',d',w'} G.X G.σ)
    (h : Assembled G O) : Assembled { G with D := D₀ } O := by
  obtain ⟨_, traces, e, fibres, action⟩ := h
  refine ⟨dec, ?_, e, ?_, action⟩
  · intro ψ f
    let a : G.X.D.space := ⟨f.val, f.property.1⟩
    let series := fun S : Set G.D.Parts =>
      let tr := operatorTrace (summandCompression (SelectedTrace.space S)
        (canonicalIntegratedAction F G.X.G G.D.reductive f.val (G.D.test a)))
      HasSum (fun i => operatorTrace (((O ψ).rep i).act f)) tr ∧
        HasSum (fun b : S => (G.D.mult b.val : ℂ) * G.D.character b.val a) tr
    exact (congrArg series (sel ψ)).mp (traces ψ f)
  · intro ψ
    exact (fibres ψ).trans (congrArg (fun S : Set G.D.Parts =>
      ((SelectedTrace.space S).comap G.discrete.subtype : Set G.discrete)) (sel ψ))

include dec sel in
private theorem onSite (h : LocalAssemblyStatement.{k,v',p',r',g',d',w',m',n'})
    (tools : LocalAssemblyTheorems.{k,v',p',r',g',d',w',m',n'})
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D)
    {J : Type} (B : HeckeSystem G.X J) (Y : ℝ → B.Classes) (rows : LinearParameters C n → B.Classes)
    (inputs : AssemblyInputs G H I R B Y) (eq : ∀ ψ, Y (G.P.t ψ) = rows ψ) :
    SiteComparison.{k,v',p',r',g',d',w',m',n'} G D₀ H I B rows := by
  intro cover invol compact M transfer
  obtain ⟨π, real, matchesAt, assembled⟩ := h tools G H I R B Y M inputs cover invol compact
    (fun ψ => by dsimp only; rw [eq ψ]; exact transfer ψ)
  refine ⟨π, real, ?_, original G D₀ dec sel _ assembled⟩
  intro ψ
  rw [← eq ψ]
  exact matchesAt ψ
end

theorem simpleAssembly : SimpleAssemblyStatement.{r,u,v,w,q,t,z,k,i,p,b,m,y,v',p',r',g',d',w',m',n'} := by
  intro hmw hd hsi hla tools hp hsys hc hr hl F _ _ Idx A D X _ _ K ram I T S B P N d U W hi hs
  have hu := (U.from_formula hmw hd hr hl W hi hs).1
  refine ⟨hu, ?_⟩
  intro A₀ E _ _ _ C n Φ O data
  obtain ⟨Y, hY⟩ := U.at_parameters hc hr hl hu.2.2.2.2.2.1 A₀ data
  refine ⟨Y, hY, ?_⟩
  intro Z R Q J hb frames locals j G₀ G s a hpl
  have inputs := hsi hp hsys hc hr hl Φ Y Z R Q U.ordinary hb frames locals j hpl
  refine ⟨inputs.1, inputs.2.1, inputs.2.2.1, ?_⟩
  intro L B' rows
  obtain ⟨Y', ⟨spec⟩, heq⟩ := inputs.2.2.2 L
  let _ := Z.affine j.val
  let _ := Z.finiteType j.val
  exact onSite G G₀.D inputs.1 (fun ψ => a.parts_eq G.T.transfer.val (Φ.t ψ) (Φ.c ψ))
    hla tools a.H (regular := a.M.classes) (D.C s).invariant (D.R s) B' Y' rows spec
    (fun ψ => heq (Φ.t ψ) (Φ.t_nonneg ψ))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
