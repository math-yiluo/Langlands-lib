import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedTrace
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SiteProbes
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AbsentComponents

/-! # Counted comparison by probes and grouped support at absent sites -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 250000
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
open Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis Langlands.TraceFormula
open Packet

section
universe k v r w m n q b d a u₁ u₂ u₃ o

/-- The local and transfer data for the three arithmetic ranges. The absent
case requires the weights and the exponent condition on the component group. -/
structure GroupedInputs {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{k}} (S : Source T C)
    (G : HeckeSimple F E C N) (M : LinearParameters C N → LocalPacket.{v,w+1,r,0,0,w} G.X)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (Y : HeckeSystem G.X J) (rows : LinearParameters C N → Y.Classes) : Prop where
  presented : PresentedFamily.{k,v,r,w,m,n,q} S G M
  cover : HeckeData.Covers G.X.U.K
  involutions : LocalInvolutions G.X.D G.σ G.X.U.K
  compact : ∀ i, G.X.D.CompactAt i
  stable : ∀ ψ, S.Admissible ψ →
    ∀ measureData : AdelicHaarFactors F G.X.G (sliceUnits G.X) (slicePlaces (M ψ).S₀),
      (∀ i ∈ slicePlaces (M ψ).S₀, measureData.localMeasure i = (M ψ).measure i) →
      ∀ L, G.X.V ⊆ L → (M ψ).S₀ ⊆ L →
        (M ψ).StableAt.{v,w+1,r,0,0,w,b,d,a} G.T.transfer.val (G.P.c ψ) Y (rows ψ) G.σ measureData L
  proper : ∀ ψ, S.Proper ψ → ∀ L (h : G.X.V ⊆ L), (M ψ).S₀ ⊆ L →
    (M ψ).LiftedAt.{v,w+1,r,0,0,w,b,d,u₁,u₂,u₃,o} G.D G.T.transfer.val
      (G.P.t ψ) (G.P.c ψ) H Y (rows ψ) G.σ h
  absent : ∀ ψ, S.Absent ψ → (∀ x : (M ψ).Γ, x + x = 0) ∧
    ∀ L, G.X.V ⊆ L → (M ψ).S₀ ⊆ L →
    ∃ (O : ↥(Y.active L) → Type b) (_ : ∀ e, Group (O e)) (_ : ∀ e, Finite (O e))
      (order : ↥(Y.active L) → ℕ), ∀ e : Y.active L,
        Y.iota e.val = (order e : ℂ)⁻¹ * (Nat.card (O e) : ℂ)⁻¹

end

universe r u v w q t z k i p b m y v' r' w' m' n' q' b' d' a' u₁ u₂ u₃ o

/-- Stable support and the counted comparison at all simple sites, retaining
one choice of actions for both the count and the corrected trace. -/
def GroupedAtSites {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)]
    {C : CuspidalData.{k}} {n : ℕ} {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (A₀ : U.Comparison) (Y : P.SpectralExpansion Φ N d O)
    {Z : P.SimpleSites} {R : HeckeRanks F E C} (Q : Z.Spectra Φ R) : Prop :=
  letI := Z.affine
  letI := Z.finiteType
  let J := Z.family Φ U.ordinary Y.W'
  let J' := Q.family U.ordinary Y.W'
  (∀ j : Z.simple, (J.stage j).Decomposition ∧
    (∀ ψ, (J'.stage j).inside ψ = (J.stage j).inside ψ)) ∧
  Nonempty (∀ j : Z.simple, PrincipalMatching (J.stage j).X) ∧
  ∀ (L : ∀ j : Z.simple, PrincipalMatching (J.stage j).X)
    (c : Z.simple → E ≃+* E) (T' : ∀ j, Target F n E (c j)) (src : ∀ j, Source (T' j) C)
    (M : ∀ j : Z.simple, LinearParameters C n → LocalPacket.{v',w'+1,r',0,0,w'} (J.stage j).X),
    let sys := fun j => (L j).system (D.proper (P.site j.val))
    let rows := fun (j : Z.simple) (ψ : LinearParameters C n) =>
      (L j).rows (D.proper (P.site j.val)) ((J'.stage j).stable (Φ.t ψ))
        (Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j).C'
    (∀ j ψ, (src j).Absent ψ → SiteProbes U Y Q A₀ ψ j) →
    (∀ j ψ, (src j).Absent ψ →
      let B₀ := D.proper (P.site j.val)
      ∀ e, StableFactors (src j) Φ R (Φ.t ψ) (Y := B₀.Y e)
        ((Q.products j (Φ.t ψ) (Φ.t_nonneg ψ)).σ e)
        ((J'.stage j).T.transfer.val ∘ (B₀.M e).T.transfer.val)
        ((Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j).C' e)) →
    (∀ j, let G := J'.stage j
          ∀ V (h : G.X.V ⊆ V), LowerInducing (src j) G R (Q.model j).H
            (_regular := (Q.model j).M.classes) (G.D.level V h)) →
    (∀ j, GroupedInputs.{k,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o}
      (src j) (J'.stage j) (M j) (Q.model j).H (_regular := (Q.model j).M.classes)
      (sys j) (rows j)) →
    (∀ j, StableSupport (src j) (J'.stage j)) ∧
    ∃ π : ∀ j ψ, (M j ψ).Actions (Z.σ j.val),
      (∀ j, CountedConclusion.{k,v',r',w',m',n',q'} (src j) (J'.stage j) (M j)
        (Q.model j).H (_regular := (Q.model j).M.classes) (D.C (P.site j.val)).invariant
        (sys j) (rows j) (J.stage j).D (π j)) ∧
      ParameterTrace U Y Q A₀ (fun j ψ => (M j ψ).model (π j ψ))

/-- Apply the simultaneous comparison after spectral induction and separation,
using grouped vanishing in the absent case. -/
def GroupedTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    (W : Formula.{v,w,v,w,0,q} B d), W.Induction →
    Formula.Separation.{v,w,v,w,0,q,t,z} W N →
    U.Conclusion ∧ ∀ (A₀ : U.Comparison)
      {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)]
      {C : CuspidalData.{k}} {n : ℕ} (Φ : HeckeParameter X E C n) (O : AutomorphicModel X.D),
      HeckeSpectralLabels.Data Φ S N d O →
      ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y ∧ Φ.Single O Y.U Y.W ∧
      HeckeParameterSlice.Result Y ∧
      ∀ (Z : P.SimpleSites) (R : HeckeRanks F E C) (Q : Z.Spectra Φ R),
        let J := Z.family Φ U.ordinary Y.W'
        R.Below n → J.Frames → HeckeSystem.SimpleFamily.LocalModels.{k,0,0,i,p,b,m,y} J →
        (∀ j : Z.simple, PrincipalPlaces (J.stage j).X) →
        GroupedAtSites.{r,u,v,w,k,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o} U A₀ Y Q

end Langlands.Endoscopy.GlobalPacket.Exhaustion
