import Langlands.Endoscopy.GlobalPacket.Exhaustion.MWParameterShell
import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedTraceProof
import Langlands.Stabilization.Spectral.AdelicUnitTestProof

/-! # Counted packets and the endoscopic trace at common levels -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 250000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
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
universe r u v w q t z k i p b m y v' r' w' m' n' q' b' d' a' u₁ u₂ u₃ o
universe p' g'
open HeckeParameterSlice HeckeRegroup

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {U : P.ComparisonData N d}
    {W : Formula.{v,w,v,w,0,q} B d} {family : Set (Situation.{v,w,v,w,0,q} F)}

section
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    {Y : P.SpectralExpansion Φ N d O} {Z : P.SimpleSites} {R : HeckeRanks F E C}

/-- The same correction at a level accounts for the difference between
all transferred pair terms and all counted packet copies. -/
def MWPacketTrace (U : P.ComparisonData N d) (Y : P.SpectralExpansion Φ N d O)
    (Q : Z.Spectra Φ R) (A₀ : U.Comparison)
    (M : ∀ j : Z.simple, LinearParameters C n →
      OccurrenceModel.{v',p',r',g',d',w'} ((Z.family Φ U.ordinary Y.W').stage j).X (Z.σ j.val)) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  ∀ f : X.D.space,
    (∃ V : J.system.Fam, J.system.Matches f V.val) ∧
    ∀ V : J.system.Fam, J.system.Matches f V.val →
    ∀ᶠ L : Finset (FinitePlace F) in atTop,
      X.V ⊆ L ∧ ram ⊆ L ∧ IsUnitOff K.L L (A₀.e f).val ∧
      (∃ g : Tests B, HeckeRegroup.Matching B L (A₀.e f) g) ∧
      ∀ g : Tests B, HeckeRegroup.Matching B L (A₀.e f) g → ∀ ψ : LinearParameters C n,
        let tr := S.trace (coeff Φ S d ψ) (A₀.e f)
        let endo := mwShellTerm Φ N B L g ψ
        let packets := FamilyTrace.term J M ψ V
        HasSum endo tr ∧ Summable packets ∧
        (∀ z, LevelCorrections.Value U Y Q V L ψ z ↔ HasSum packets ((∑' a, endo a) - z)) ∧
        ∀ z, LevelCorrections.Value U Y Q V L ψ z ↔ z = (∑' a, endo a) - ∑' i, packets i

/-- This refinement applies also when the counted models were obtained by
another construction with the same `ParameterTrace`. -/
theorem MWRecovery.packetTrace (h : MWRecovery U W family) {A₀ : U.Comparison}
    (hY : U.AtParameters A₀ Y) {Q : Z.Spectra Φ R}
    {M : ∀ j : Z.simple, LinearParameters C n →
      OccurrenceModel.{v',p',r',g',d',w'} ((Z.family Φ U.ordinary Y.W').stage j).X (Z.σ j.val)}
    (ht : ParameterTrace U Y Q A₀ M) : MWPacketTrace U Y Q A₀ M := by
  intro f
  refine ⟨(ht.2 f).1, ?_⟩
  intro V hV
  have hc : IsCompact (CanonicalSelectedTrace.outside
      (G := X.G) K.L ∅ : Set (AdelicGroupPoints F X.G)) := by
    rw [← K.away_eq]
    exact (K.away ∅).isCompact.image continuous_subtype_val
  have hu := (adelicUnitTest F _ T _ K.compact K.eventual hc).1 (A₀.e f)
  filter_upwards [hu, (ht.2 f).2 V hV] with L hL hf
  obtain ⟨hv, ⟨l, hl⟩, sums⟩ := hf
  have hr := U.aligned.ramified.trans hv
  refine ⟨hv, hr, hL, ?_, ?_⟩
  · have he (j : B.J) : ∃ g, j ∈ B.E L → (B.source j).tests.IsMatch L (A₀.e f) g := by
      have ht' := HeckeCanonical.laws.{r,u,v,w}.transfer (B.source j).tests (B.source j).norms
        (B.source j).stable (U.endoscopy.each j).induction (A₀.e f)
      by_cases hj : j ∈ B.E L
      · have hbad := (U.endoscopy.each j).bad.trans
          (Finset.union_subset hr ((B.level L hr j).mp hj))
        obtain ⟨g, hg⟩ := ht'.2.1 L hbad hL
        exact ⟨g, fun _ => hg⟩
      · obtain ⟨_, g, _⟩ := ht'.1.exists
        exact ⟨g, fun hm => absurd hm hj⟩
    choose g hg using he
    exact ⟨g, hg⟩
  intro g hg ψ tr endo packets
  have hs : HasSum endo tr := by
    rw [← hl] at hg
    have hs := h.shell hY ht.1 hv l g hg ψ
    rw [hl] at hs
    exact hs
  obtain ⟨_, ⟨z₀, hz₀, _⟩, hz⟩ := sums ψ
  have hp : HasSum packets (tr - z₀) := (hz z₀).mp hz₀
  refine ⟨hs, hp.summable, fun z => ?_, fun z => ?_⟩
  · rw [hs.tsum_eq]
    exact hz z
  · rw [hs.tsum_eq, hp.tsum_eq, sub_sub_cancel, hz z]
    exact ⟨fun hsum => sub_right_injective (hsum.unique hp), fun e => e.symm ▸ hp⟩

end

/-- Counted conclusions and both trace comparisons use one choice of
actions on the selected local packet copies. -/
def MWCountedAtSites (U : P.ComparisonData N d)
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
    (∀ j, RangeInputs.{k,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o}
      (src j) (J'.stage j) (M j) (Q.model j).H (_regular := (Q.model j).M.classes)
      (sys j) (rows j)) →
    ∃ π : ∀ j ψ, (M j ψ).Actions (Z.σ j.val),
      (∀ j, CountedConclusion.{k,v',r',w',m',n',q'} (src j) (J'.stage j) (M j)
        (Q.model j).H (_regular := (Q.model j).M.classes) (D.C (P.site j.val)).invariant
        (sys j) (rows j) (J.stage j).D (π j)) ∧
      ParameterTrace U Y Q A₀ (fun j ψ => (M j ψ).model (π j ψ)) ∧
      MWPacketTrace U Y Q A₀ (fun j ψ => (M j ψ).model (π j ψ))

/-- Recover the coefficient systems, evaluate any compatible geometric
transfer, and count on the same spectral expansion and Hecke comparison. -/
theorem MWInduction.counted (h : MWInduction.{r,u,v,w,q,t,z} U W family) :
    MWRecovery U W family ∧ U.Conclusion ∧ ∀ (A₀ : U.Comparison),
    (∀ V hr (M : MWTransfer B (W.geometry V hr)),
      (W.geometry V hr).C.StableBelow (W.geometry V hr).j → MWMatching A₀ M) ∧
    ∀
      {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)]
      {C : CuspidalData.{k}} {n : ℕ} (Φ : HeckeParameter X E C n) (O : AutomorphicModel X.D),
      HeckeSpectralLabels.Data Φ S N d O →
      ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y ∧ Φ.Single O Y.U Y.W ∧
      HeckeParameterSlice.Result Y ∧
      ∀ (Z : P.SimpleSites) (R : HeckeRanks F E C) (Q : Z.Spectra Φ R),
        let J := Z.family Φ U.ordinary Y.W'
        R.Below n → J.Frames → HeckeSystem.SimpleFamily.LocalModels.{k,0,0,i,p,b,m,y} J →
        (∀ j : Z.simple, PrincipalPlaces (J.stage j).X) →
        MWCountedAtSites.{r,u,v,w,k,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o} U A₀ Y Q := by
  obtain ⟨H, hU, hi, hs, _⟩ := h.comparison
  refine ⟨H, hU, fun A₀ => ⟨fun _ hr M => H.matching A₀ hr M, ?_⟩⟩
  intro E _ _ _ _ C n Φ O data
  obtain ⟨Y, hY, single, slice, sites⟩ :=
    (countedTrace.{r,u,v,w,q,t,z,k,i,p,b,m,y,v',r',w',m',n',q',b',d',a',u₁,u₂,u₃,o}
      Descent.tripletDescent U W hi hs).2 A₀ Φ O data
  refine ⟨Y, hY, single, slice, ?_⟩
  intro Z R Q J below frames localModels principal
  have s := sites Z R Q below frames localModels principal
  refine ⟨s.1, s.2.1, ?_⟩
  intro L c T' src M sys rows inputs
  obtain ⟨π, hπ, ht⟩ := s.2.2 L c T' src M inputs
  exact ⟨π, hπ, ht, H.packetTrace hY ht⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
