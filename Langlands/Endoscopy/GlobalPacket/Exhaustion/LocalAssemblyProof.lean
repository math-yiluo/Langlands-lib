import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAssembly

/-! # Realizing local packets and comparing the resulting Hilbert sum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5800
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.HarmonicAnalysis Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter FibreComparison
open Langlands.Endoscopy.Parameter.GlobalGL Packet
open Langlands.Stabilization
universe s v p r g d w m n
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

private theorem transfersOn {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (M : LocalPacket.{v,p,r,g,d,w} X)
    (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (B : HeckeSystem X J) (Y : B.Classes) {σ : HeckeData.Symmetries F X.G}
    (h : M.Transfers.{v,p,r,g,d,w,m,n} D q t c H B Y σ) (π : M.Actions σ)
    (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces M.S₀))
    (hn : ∀ i ∈ slicePlaces M.S₀, N.localMeasure i = M.measure i)
    (T : SliceFamily X σ M.S₀) (j : T.J) :
    (M.model π).EllipticSlice.{0,0,0,v,p,r,g,d,w,m,n} D q t c H B Y M.models N T j ∨
    (M.model π).ProperSlice.{0,0,0,v,p,r,g,d,w,m,n} D q t c H B Y T j := by
  have mem (x : T.V j) : (T.level j x).val ∈ X.D.symmetric σ := by
    rw [T.same]
    exact (T.test j x).property
  rcases h N hn (T.S j) (T.admissible j) (T.large j) with he | hp
  · obtain ⟨empty, two, data, R, s, cover, weight, lift⟩ := he
    let L : (M.model π).EllipticData.{0,v,p,r,g,d,w,m,n} B (T.S j) :=
      { data := data
        covers := cover
        orbits := R
        iota := weight
        two := two
        distinguished := s
        sign := fun e a => M.ε (s + R.element e a)
        sign_eq := fun _ _ => rfl }
    refine Or.inl ⟨empty, L, ?_⟩
    intro x _ u sep z hz
    rw [← T.same j x] at sep
    obtain ⟨y, hy, out, stable⟩ := lift (T.level j x) (mem x) u (T.v j) sep z hz
    refine ⟨y, hy, ⟨{
      value := fun e a i => ∑ b : (M.P i).Occ,
        (M.P i).pairing b (M.loc i (s + R.element e a)) * M.models.values N (T.S j) u z i b
      scalar := fun _ _ _ => 1
      outside := out
      stable := stable
      normalize := fun _ _ => Finset.prod_const_one
      transfer := fun _ _ _ _ => (one_mul _).symm }⟩⟩
  · obtain ⟨empty, single, W, gw, P, gp, L, a, p₀, R, hs, ha, hσ, U, k, hd, hb, lift⟩ := hp
    exact Or.inr ⟨empty, single, W, gw, P, gp, L, a, p₀, R, hs, ha, hσ, U, k, hd, hb,
      fun x _ => lift (T.level j x) (mem x)⟩

theorem localAssembly : LocalAssemblyStatement.{s,v,p,r,g,d,w,m,n} := by
  intro h F _ _ K _ _ _ U N G A _ _ _ _ _ κ H _ _ I R J B Y M D cover invol compact transfer
  have a := h.assembly
  have realize (ψ : LinearParameters U N) : ∃ π : (M ψ).Actions G.σ, (M ψ).Realizes π := by
    obtain ⟨T⟩ := h.family h.compact h.norm h.adelic h.tests h.infinite h.bounded h.level
      h.finite h.product a.levels h.restricted G.D G.σ compact cover (M ψ).S₀
    obtain ⟨P, complete, act⟩ := h.models h.smooth h.actions h.hilbert h.packet a.pureFactors
      h.uniform a.factors a.operators a.action a.range a.bounds a.trace G.D cover
      (C := (M ψ).P) (M ψ).models
    obtain ⟨π, real⟩ := act G.σ T
    exact ⟨π, P, T, complete, real⟩
  choose π real using realize
  refine ⟨π, real, h.onSlices a G H I R B Y (fun ψ => (M ψ).model (π ψ)) D cover invol ?_⟩
  intro ψ
  obtain ⟨P, T, complete, action⟩ := real ψ
  obtain ⟨haar, hn⟩ := (a.factors (X := G.X) cover (M ψ).S₀ (M ψ).measure (M ψ).haar).1
  exact ⟨(M ψ).S₀, (M ψ).models, P, haar, T, complete, action, (M ψ).unique, (M ψ).trivial,
    transfersOn (M ψ) G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ) H B (Y (G.P.t ψ))
      (transfer ψ) (π ψ) haar hn T⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
