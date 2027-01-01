import Langlands.Endoscopy.GlobalPacket.Exhaustion.MWCounted
import Langlands.Stabilization.Global.HeckeComparisonProof

/-! # The discrete trace from corrected packet sums by radius -/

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
universe r u v w k v' p' r' g' d' w'
open HeckeParameterSlice HeckeRegroup

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {U : P.ComparisonData N d}
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    {Y : P.SpectralExpansion Φ N d O} {Z : P.SimpleSites} {R : HeckeRanks F E C}
    {A₀ : U.Comparison}

/-- Sum a parameter expansion at each nonnegative radius first, then take
the sum of these finite totals over radii. -/
structure MWRadius (Φ : HeckeParameter X E C n) (A₀ : U.Comparison) (f : X.D.space)
    (a : LinearParameters C n → ℂ) : Prop where
  finite : ∀ s : ℝ, 0 ≤ s → (Function.support fun ψ : {ψ // Φ.t ψ = s} => a ψ.val).Finite
  sum : ∀ s : ℝ, 0 ≤ s → HasSum (fun ψ : {ψ // Φ.t ψ = s} => a ψ.val) (A₀.L s f)
  total : HasSum (fun s : {s : ℝ // 0 ≤ s} => ∑' ψ : {ψ // Φ.t ψ = s.val}, a ψ.val)
    (S.trace d (A₀.e f))

/-- Regroup the ambient class expansion at the identity map. The support
condition identifies its image inside the parameters of the given radius. -/
theorem MWRadius.of_trace (hY : U.AtParameters A₀ Y) (f : X.D.space)
    (a : LinearParameters C n → ℂ)
    (ha : ∀ ψ, a ψ = S.trace (coeff Φ S d ψ) (A₀.e f)) : MWRadius Φ A₀ f a := by
  have hval (ψ : LinearParameters C n) : a ψ = Φ.form id Y.W ψ f := by
    rw [ha ψ, ← hY.same]
    exact (HeckeParameterSlice.result Y U.realizes.1).value ψ f
  have fixed (s : ℝ) (hs : 0 ≤ s) :
      (Function.support fun ψ : {ψ // Φ.t ψ = s} => a ψ.val).Finite ∧
      HasSum (fun ψ : {ψ // Φ.t ψ = s} => a ψ.val) (A₀.L s f) := by
    let j := fun ψ : {ψ // Φ.t ψ = s} => Φ.c ψ.val
    have hj : Function.Injective j := fun _ _ h => Subtype.ext (Y.inputs.rigid.injective h)
    let x := X.regroup id (Y.W s) f
    have hx : (fun ψ : {ψ // Φ.t ψ = s} => a ψ.val) = x ∘ j := by
      funext ψ
      rw [hval]
      unfold HeckeParameter.form
      rw [ψ.property]
      rfl
    have hz : ∀ c ∉ Set.range j, x c = 0 := by
      intro c hc
      have hn : ¬ Φ.Occurs s c := by
        rintro ⟨ψ, ht, rfl⟩
        exact hc ⟨⟨ψ, ht⟩, rfl⟩
      change X.component id (Y.W s) c f = 0
      rw [(hY.support s hs).2.2.2 c hn]
      rfl
    rw [hx]
    constructor
    · apply (x.support.finite_toSet.preimage hj.injOn).subset
      exact fun _ h => Finsupp.mem_support_iff.mpr h
    · apply (hj.hasSum_iff hz).mpr
      rw [← hY.radius, ← (X.grouped_of_expands (Y.expansions.trace s hs) id).total f]
      exact hasSum_sum_of_ne_finset_zero fun _ h => Finsupp.notMem_support_iff.mp h
  refine ⟨fun s hs => (fixed s hs).1, fun s hs => (fixed s hs).2, ?_⟩
  exact (A₀.evaluation f).total.congr_fun fun s => (fixed s.val s.property).2.tsum_eq

/-- One correction function works for every active matching family. Both
parameter expansions have finite support at each radius and yield the full
discrete trace in radius order. -/
theorem MWPacketTrace.byRadius (hY : U.AtParameters A₀ Y) {Q : Z.Spectra Φ R}
    {M : ∀ j : Z.simple, LinearParameters C n →
      OccurrenceModel.{v',p',r',g',d',w'} ((Z.family Φ U.ordinary Y.W').stage j).X (Z.σ j.val)}
    (ht : MWPacketTrace U Y Q A₀ M) (f : X.D.space) :
    let J := Z.family Φ U.ordinary Y.W'
    ∀ V : J.system.Fam, J.system.Matches f V.val →
    ∀ᶠ L : Finset (FinitePlace F) in atTop,
      (∃ g : Tests B, HeckeRegroup.Matching B L (A₀.e f) g) ∧
      (∃! δ : LinearParameters C n → ℂ, ∀ ψ, LevelCorrections.Value U Y Q V L ψ (δ ψ)) ∧
      ∀ δ : LinearParameters C n → ℂ, (∀ ψ, LevelCorrections.Value U Y Q V L ψ (δ ψ)) →
        MWRadius Φ A₀ f (fun ψ => (∑' i, FamilyTrace.term J M ψ V i) + δ ψ) ∧
        ∀ g : Tests B, HeckeRegroup.Matching B L (A₀.e f) g →
          MWRadius Φ A₀ f (fun ψ => ∑' a, mwShellTerm Φ N B L g ψ a) ∧
          ∀ s : ℝ, A₀.L s f = endoscopic B L s g := by
  intro J V hV
  filter_upwards [(ht f).2 V hV] with L hL
  obtain ⟨_, hr, hu, hex, data⟩ := hL
  obtain ⟨g₀, hg₀⟩ := hex
  refine ⟨⟨g₀, hg₀⟩, ?_, ?_⟩
  · let δ := fun ψ => (∑' a, mwShellTerm Φ N B L g₀ ψ a) - ∑' i, FamilyTrace.term J M ψ V i
    refine ⟨δ, fun ψ => ((data g₀ hg₀ ψ).2.2.2 _).mpr rfl, ?_⟩
    exact fun δ' hδ' => funext fun ψ => ((data g₀ hg₀ ψ).2.2.2 _).mp (hδ' ψ)
  intro δ hδ
  constructor
  · apply MWRadius.of_trace hY
    intro ψ
    have hp := ((data g₀ hg₀ ψ).2.2.1 _).mp (hδ ψ)
    exact (eq_sub_iff_add_eq.mp hp.tsum_eq).trans (data g₀ hg₀ ψ).1.tsum_eq
  intro g hg
  refine ⟨MWRadius.of_trace hY f _ (fun ψ => (data g hg ψ).1.tsum_eq), ?_⟩
  intro s
  let H := HeckeCanonical.laws.{r,u,v,w}.trace
  rw [A₀.radius]
  exact ((H.size H.regroup H.regroup H.unit H.unit H.finite H.finite H.level H.transfer
    H.decompose B N U.endoscopy U.norms L hr (A₀.e f) hu g hg s).2.2 d U.realizes.1).1
      (Y.inputs.identity L hr)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
