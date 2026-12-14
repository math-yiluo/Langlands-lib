import Langlands.Shimura.Unitary.HarrisClozelSpectrumDescent
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLSummand

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel
open Langlands.Global.RestrictionSplitCentre
section Occurrence
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

variable {hG U hU μp μinf S} (R : TraceSpectrum hG U hU μp μinf S)
  (hCST : CentralSplitTorusCharacterStatement.{0}) (j : R.parts)

/-- A summand as a subrepresentation of the canonical right action. -/
def TraceSpectrum.subrep : Subrepresentation (canonicalL2RightAction F G hCST hG) :=
  ⟨j.val, (R.irr j).2.2.1⟩

theorem TraceSpectrum.closedIrreducible : IsClosedIrreducible (R.subrep hCST j) := by
  refine ⟨(R.irr j).1, (R.irr j).2.1, fun T hT hc => ?_⟩
  exact (R.irr j).2.2.2 T.toSubmodule hT hc (fun g _ hx => T.apply_mem_toSubmodule g hx)

theorem TraceSpectrum.localEmbedding (p : Global.FinitePlace F) :
    letI := (R.irr j).2.1.completeSpace_coe
    ∃ f : ((R.factor j).ρ p).IntertwiningMap
      ((R.subrep hCST j).toRepresentation.comp (ofPlace F G (.inr p))), Function.Injective f := by
  have := (R.irr j).2.1.completeSpace_coe
  obtain ⟨e, he, hr, ha⟩ := (R.factor j).embedding p
  exact exists_localIntertwiningMap_of_range_le (R.subrep hCST j) _
    ((R.factor j).irreducible p) e he hr ha
end Occurrence

open Langlands.Automorphic Langlands.Global.AdelicFunctoriality KottwitzUnramified
open CentralSimpleUnitaryData
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [FiniteDimensional F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
  [Module.Finite ℚ A] (hCST : CentralSplitTorusCharacterStatement.{0})
  {hG₀ : IsConnectedReductive D.rationalUnitaryGroupScheme}
  (π : ∀ w : Global.FinitePlace F, LocalRealization F (r + 1) w)

local notation "G₀" => D.rationalUnitaryGroupScheme

/-- The finite-place conclusion of stable descent, with the exceptional set of
primes allowed to depend on the compact open adelic level. -/
def HasFiniteDescent (T : Subrepresentation (canonicalL2RightAction ℚ G₀ hCST hG₀)) : Prop :=
  ∀ Kf : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints,
    ∃ S₀ : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S₀ →
      IsUnramifiedAt (rationalPrimePlace p) F →
      ∀ ch : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1),
        D.IsChartLevelComponent p Kf ch →
        ∃ (Y : ModuleCat.{0} ℂ) (τ : Representation ℂ
            (PlaceGroupPoints ℚ G₀ (.inr (rationalPrimePlace p))) Y),
          τ.IsIrreducible ∧ IsAdmissible τ ∧
          (∃ f : τ.IntertwiningMap (T.toRepresentation.comp
            (ofPlace ℚ G₀ (.inr (rationalPrimePlace p)))), Function.Injective f) ∧
          IsUnramifiedBaseChange ch τ (fun u => π u.1)

variable {t : Finset (Global.FinitePlace ℚ)}
  {K : ∀ q : Global.FinitePlace ℚ,
    OpenSubgroup (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  {hK : ∀ q, IsCompact (K q : Set (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q)))}
  {mU : ∀ q : Global.FinitePlace ℚ,
    Measure (PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr q))}
  [∀ q, (mU q).IsHaarMeasure]
  {νinf : Measure (InfiniteAdelicGroupPoints ℚ D.rationalUnitaryGroupScheme)}
  (R : TraceSpectrum hG₀ K hK mU νinf t)

theorem TraceSpectrum.hasFiniteDescent (j : R.parts)
    (h : letI := (R.irr j).2.1.completeSpace_coe
         ∀ᶠ q : AwayPlaces ℚ t in Filter.cofinite, ∀ c : TraceCharts D q.1,
           IsUnramifiedBaseChange c.1 ((R.factor j).ρ q.1) (fun w => π w.1)) :
    HasFiniteDescent hCST π (R.subrep hCST j) := by
  have := (R.irr j).2.1.completeSpace_coe
  let P := fun (q : Global.FinitePlace ℚ) (c : UnramifiedChart D.toSecondKindInvolution q (r + 1)) =>
    IsUnramifiedBaseChange c ((R.factor j).ρ q) (fun w => π w.1)
  have hp : ∀ᶠ q in Filter.cofinite, ∀ c, IsTraceChart c → P q c := by
    have hb := Filter.eventually_cofinite.mp h
    apply Filter.eventually_cofinite.mpr
    refine (t.finite_toSet.union (hb.image Subtype.val)).subset ?_
    intro q hq
    by_cases hqt : q ∈ t
    · exact Or.inl hqt
    · exact Or.inr ⟨⟨q, hqt⟩, fun hh => hq (fun c hc => hh ⟨c, hc⟩), rfl⟩
  intro Kf
  obtain ⟨s, hs⟩ := exists_finset_of_eventually_traceChart D P hp Kf
  refine ⟨s, fun p _ hps _ ch hc => ?_⟩
  let q := rationalPrimePlace p
  exact ⟨ModuleCat.of ℂ ((R.factor j).V q), (R.factor j).ρ q,
    (R.factor j).irreducible q, (R.factor j).admissible q,
    R.localEmbedding hCST j q, hs p hps ch hc⟩

end Langlands.Shimura.HarrisClozel
