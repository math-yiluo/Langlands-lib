import Langlands.Stabilization.Ordinary.Spectral.RadiusTransfer
import Langlands.Stabilization.Spectral.AdelicDiscreteDecompositionProof
import Langlands.Stabilization.Spectral.AdelicSpectralIdentity
import Langlands.Stabilization.Global.HeckeRegroupProof

/-! # A single imaginary radius in the adelic discrete identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option synthInstance.maxHeartbeats 240000
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Spectral
open Langlands.Stabilization.Global.HeckeRegroup

namespace Langlands.Stabilization.Ordinary.Spectral.FixedRadius

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}
  {S : AdelicSpectrum.{v,w} D K ram I} {N : AdelicSpectralNorms D}
  {B : AdelicEndoscopicFamily.{v,w,v',w',u} S} {d : I → ℂ} {t : ℝ}

/-- The endoscopic sum at level `V`, with radius measured after transfer. -/
def endoscopic (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (N : AdelicSpectralNorms D)
    (t : ℝ) {V : Finset (FinitePlace F)} (g : B.Matches V) : ℂ :=
  ∑ j ∈ (B.E V).attach, B.weight j.val * transported (B.source j.val) N t (g j)

/-- Unit-test equality at this radius, with arbitrary matching source tests. -/
def Identity (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (N : AdelicSpectralNorms D)
    (d : I → ℂ) (t : ℝ) : Prop :=
  ∀ V, ram ⊆ V → ∀ f : D.Test, IsUnitOff K.L V f.val → ∀ g : B.Matches V,
    (∀ j, (B.source j.val).tests.IsMatch V f (g j)) →
      piece S N d t f = endoscopic B N t g

theorem formula (h : B.Inputs N) {V : Finset (FinitePlace F)} (hV : ram ⊆ V)
    {f : D.Test} (hf : IsUnitOff K.L V f.val) {g : B.Matches V}
    (hg : ∀ j, (B.source j.val).tests.IsMatch V f (g j)) (t : ℝ) :
    piece S N B.coefficients t f = endoscopic B N t g := by
  have hs := adelicLevelSum S N B.r B.E B.weight (fun j => (B.source j).rows.total)
    (fun j => (adelicTransferRealization _ _ _ _ _ (h.each j).induction (h.each j).bounds
      (h.each j).coherent (h.each j).comparison).1) B.level h.support h.archimedean
  have he := ((hs.2.2 V hV).2 f hf).2.1
  obtain ⟨T, ht⟩ := (adelicTestTypes D K).2.1 f
  have ha (j : B.J) : Summable (fun ν : Shell N t =>
      S.traceAt (B.source j).rows.total ν.val f) :=
    ((hs.1 j).absolute T f ht).of_norm.subtype _
  have hw : HasSum (fun ν : Shell N t => S.traceAt B.coefficients ν.val f)
      (∑ j ∈ B.E V, B.weight j * piece S N (B.source j).rows.total t f) :=
    (hasSum_sum (s := B.E V) fun j _ => (ha j).hasSum.mul_left (B.weight j)).congr_fun
      (fun ν => he ν.val)
  refine hw.tsum_eq.trans ?_
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (B.weight j.val * ·) (on_match (h.each j.val)
    (Finset.union_subset hV ((B.level V hV j.val).mp j.property)) (hg j) t)

/-- Existence of lifts prevents a vacuous identity at a level. -/
theorem identity_iff (h : B.Inputs N) : Identity B N d t ↔
    trace S N t d = trace S N t B.coefficients := by
  constructor
  · intro hi
    funext f
    have hd := adelicDiscreteDecomposition B N h
    obtain ⟨V, hV, hf⟩ := (adelicUnitSum S N _ hd.1 f).1.exists
    have he (j : ↥(B.E V)) := (((hd.2.2.1 V hV).2 f hf).2 j.val j.property).1
    choose g hg using he
    exact (hi V hV f hf g hg).trans (formula h hV hf hg t).symm
  · intro he V hV f hf g hg
    exact (congrFun he f).trans (formula h hV hf hg t)

theorem Identity.at_pair (hi : Identity B N d t) (h : B.Inputs N) (hd : S.IsSemiFinite N d)
    (peaks : S.AdmitsPeaks N Set.univ) (V : Finset (FinitePlace F)) (hV : ram ⊆ V)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (hν : N.imaginarySize ν = t)
    (c : K.Character V) : S.part d V ν c = B.atPair V ν c := by
  have hb := adelicDiscreteDecomposition B N h
  have hv : project S N t d = project S N t B.coefficients := by
    apply ((adelicTraceDetermination S N _ _ (semiFinite hd t) (semiFinite hb.1 t)).2.2 peaks).mp
    rw [trace_project, trace_project, (identity_iff h).mp hi]
    exact Eventually.of_forall fun _ _ _ => rfl
  rw [← part_project S N d V c hν, hv, part_project S N B.coefficients V c hν,
    (hb.2.2.1 V hV).1 ν c]

/-- The reverse direction at one radius uses no separating multiplier. -/
theorem of_pairs (h : B.Inputs N) (hd : S.IsSemiFinite N d)
    (hp : ∀ V, ram ⊆ V → ∀ ν, N.imaginarySize ν = t → ∀ c,
      S.part d V ν c = B.atPair V ν c) : Identity B N d t := by
  intro V hV f hf g hg
  rw [← formula h hV hf hg t]
  have hb := adelicDiscreteDecomposition B N h
  apply tsum_congr
  intro ν
  have hd₁ := ((adelicUnitSum S N d hd f).2 V hV hf).2.1 ν.val
  have hd₂ := ((adelicUnitSum S N B.coefficients hb.1 f).2 V hV hf).2.1 ν.val
  rw [← hd₁.2.tsum_eq, ← hd₂.2.tsum_eq]
  apply tsum_congr
  intro c
  rw [hp V hV ν.val ν.property c, (hb.2.2.1 V hV).1 ν.val c]

/-- MW X.8.1(2) in the common normalized basis. -/
theorem spectral_iff (h : B.Inputs N) (hd : S.IsSemiFinite N d)
    (peaks : S.AdmitsPeaks N Set.univ) :
    (∀ t, 0 ≤ t → Identity B N d t) ↔ B.SpectralIdentity d := by
  constructor
  · intro hi V hV ν c
    have hn : 0 ≤ N.imaginarySize ν := by
      obtain ⟨_, _, _, _, _, _, hh⟩ := N.spec
      obtain ⟨⟨Λ, hΛ⟩, hsize⟩ := hh ν
      rw [(hsize Λ hΛ).2]
      exact Real.sqrt_nonneg _
    exact (hi _ hn).at_pair h hd peaks V hV ν rfl c
  · exact fun hp _ _ => of_pairs h hd fun V hV ν _ => hp V hV ν

/-- MW X.8.1(1) as an equality of distributions. -/
theorem distribution_iff (h : B.Inputs N) (hd : S.IsSemiFinite N d)
    (peaks : S.AdmitsPeaks N Set.univ) :
    (∀ t, 0 ≤ t → Identity B N d t) ↔ S.trace d = B.distribution := by
  have hb := adelicDiscreteDecomposition B N h
  rw [← hb.2.1]
  constructor
  · intro hi
    funext f
    have hp := Langlands.Stabilization.Global.heckeRegroup adelicUnitSum adelicLevelSum S N
    have h₁ := (hp d hd f).2.1
    have h₂ := (hp B.coefficients hb.1 f).2.1
    exact h₁.unique (h₂.congr_fun fun t => congrFun ((identity_iff h).mp (hi t.val t.property)) f)
  · intro he t _
    have heq := ((adelicTraceDetermination S N d _ hd hb.1).2.2 peaks).mp
      (Eventually.of_forall fun _ f _ => congrFun he f)
    exact (identity_iff h).mpr (congrArg (trace S N t) heq)

end Langlands.Stabilization.Ordinary.Spectral.FixedRadius

#check Langlands.Stabilization.Ordinary.Spectral.FixedRadius.Identity
