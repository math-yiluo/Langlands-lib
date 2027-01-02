import Langlands.Endoscopy.GlobalPacket.Exhaustion.RemainingSites
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SiteIdentities

/-! # Counting by arithmetic range on a single spectral expansion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 24000000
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
open Filter HeckeBlockRadius
open Langlands.Endoscopy.Classification

universe r u v w q t z k i p b m y v' r' w' m' n' q' b' d' a' u₁ u₂ u₃ o
universe m₀ v₀ w₀ b₀ a₁ a₂ a₃ a₄ a₅ p₀ q₀ t₀ b₁ b₂ b₃ s

/-- At parameters of the expansion, distinguish admissible, proper and
absent sites. The same actions supply the multiplicity comparison and the
corrected parameter trace. -/
def SiteExhaustion {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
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
    (∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (HeckeDualBlocks.Chart Φ hv)) →
    Opposite Φ →
    SiteComparisons.{r,u,v,w,k,m₀,v₀,w₀,b₀,a₁,a₂,a₃,a₄,a₅,p₀,q₀,t₀,b₁,b₂,b₃,s} U Y Z R c T' src →
    let omitted := fun ψ => {e : B.J | ∃ h : e ∈ Z.simple, (src ⟨e, h⟩).Absent ψ}
    (∀ ψ, SiteLocalizations.{k,i,p,b,m,y} J ψ (omitted ψ)) →
    (∀ j, let G := J'.stage j
          ∀ V (h : G.X.V ⊆ V), SelectedLabels.{k,v',r',w',m',n',q'} (src j) G R
            (Q.model j).H (_regular := (Q.model j).M.classes) (G.D.level V h)) →
    (∀ j ψ, (src j).Absent ψ →
      let B₀ := D.proper (P.site j.val)
      let G := J'.stage j
      let W := Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j
      ∀ e, ProjectedProducts (src j) Φ R (Φ.t ψ) (Y := B₀.Y e) (X := G.X)
        ((Q.products j (Φ.t ψ) (Φ.t_nonneg ψ)).σ e) (B₀.M e).T G.T (W.L' e) (W.U' e)) →
    (∀ j, GroupedInputs.{k,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o}
      (src j) (J'.stage j) (M j) (Q.model j).H (_regular := (Q.model j).M.classes)
      (sys j) (rows j)) →
    (∀ ψ : LinearParameters C n, (ψ.val.val.card = 1 → ∃ j, (src j).Admissible ψ)) ∧
    (∀ j ψ, (src j).Absent ψ → (J.stage j).selected ψ = ∅ ∧
      J.traceForm ψ (Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)) j = 0) ∧
    (∀ j, StableSupport (src j) (J'.stage j)) ∧
    ∃ π : ∀ j ψ, (M j ψ).Actions (Z.σ j.val),
      (∀ j, CountedConclusion.{k,v',r',w',m',n',q'} (src j) (J'.stage j) (M j)
        (Q.model j).H (_regular := (Q.model j).M.classes) (D.C (P.site j.val)).invariant
        (sys j) (rows j) (J.stage j).D (π j)) ∧
      ParameterTrace U Y Q A₀ (fun j ψ => (M j ψ).model (π j ψ))

/-- With the three late comparison theorems, spectral induction and
separation yield the expansion and the site comparisons on it. -/
def SiteExhaustionStatement : Prop :=
  LateSiegelComparisonStatement.{k,v₀,w₀,b₀,0,0,m₀} → LateUnitaryPairStatement.{k,v₀,w₀,b₀,0,0,m₀} →
  LateSupplementRowsStatement.{a₁,a₂,a₃,a₄,a₅,p₀,m₀,q₀,t₀} →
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
        SiteExhaustion.{r,u,v,w,k,i,p,b,m,y,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o,
          m₀,v₀,w₀,b₀,a₁,a₂,a₃,a₄,a₅,p₀,q₀,t₀,b₁,b₂,b₃,s} U A₀ Y Q

end Langlands.Endoscopy.GlobalPacket.Exhaustion
