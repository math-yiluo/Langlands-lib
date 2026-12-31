import Langlands.Stabilization.Global.HeckeFromMW
import Langlands.Stabilization.Ordinary.Spectral.RadiusMetric

/-! # Twisted comparison at one radius with the metric on related characters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Ordinary.Spectral.FixedRadius (RestrictionMetric)

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup
universe r u v w

namespace HeckeMetric
variable {F : Type} [Field F] [NumberField F]
  {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {N : AdelicSpectralNorms T} {d : I → ℂ}
  {V : Finset (FinitePlace F)} {t : ℝ}

/-- Only the scalar evaluations at the individual pairs on this radius. -/
def AtShell (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (N : AdelicSpectralNorms T)
    (d : I → ℂ) (V : Finset (FinitePlace F)) (t : ℝ) : Prop :=
  ∀ f : T.Test, IsUnitOff K.L V f.val → ∀ ν, N.imaginarySize ν = t → ∀ c,
    S.trace (S.part d V ν c) f = S.trace (B.atPair V ν c) f

theorem atShell (hp : B.SpectralIdentity d) (hV : ram ⊆ V) : AtShell B N d V t := by
  intro f _ ν _ c
  rw [hp V hV]

/-- A matching test detects exactly the rows on which the infinitesimal
restriction can be used. The metrics are needed only at active data. -/
theorem at_test (hb : B.Inputs N) (hd : S.IsSemiFinite N d) (hV : ram ⊆ V)
    (h : AtShell B N d V t) (m : ∀ j ∈ B.E V, Nonempty (RestrictionMetric (B.source j) N))
    {f : T.Test} (hf : IsUnitOff K.L V f.val) {g : Tests B} (hg : Matching B V f g) :
    piece S N d t f = endoscopic B V t g := by
  have hh := adelicDiscreteDecomposition B N hb
  have hpart := (hh.2.2.1 V hV).1
  have same : piece S N d t f = piece S N B.coefficients t f := by
    apply tsum_congr
    intro ν
    have hs := ((adelicUnitSum S N d hd f).2 V hV hf).2.1 ν.val
    have hc := ((adelicUnitSum S N B.coefficients hh.1 f).2 V hV hf).2.1 ν.val
    rw [← hs.2.tsum_eq, ← hc.2.tsum_eq]
    exact tsum_congr fun c => by rw [hpart, h f hf ν.val ν.property]
  let g' : B.Matches V := fun j => g j.val
  have he := Ordinary.Spectral.FixedRadius.formula hb hV hf (g := g')
    (fun j => hg j.val j.property) t
  refine same.trans (he.trans ?_)
  unfold Ordinary.Spectral.FixedRadius.endoscopic endoscopic
  rw [← Finset.sum_attach (B.E V)]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨C⟩ := m j.val j.property
  exact congrArg (B.weight j.val * ·) (C.on_match (hb.each j.val)
    (Finset.union_subset hV ((B.level V hV j.val).mp j.property)) (hg j.val j.property) t)

variable {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} (P : D.Twisted B)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {κ : Type} (H : HeckeLevi X E κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
  {L : ℝ → X.D.space →ₗ[ℂ] ℂ}

omit [IsAffineHom X.G.X.hom] in
theorem weight (j : B.J) : P.system.iota j = B.weight j := by
  have W := HeckeCanonical.laws.{r,u,v,w}.centre
  have h := (W.weights W.comparison W.determinant W.kernel W.indices W.even
    W.orders W.cyclic W.products (B.globalData j) P.reductive (P.cartan j)).2
    P.modelOrder P.model
  exact congrArg (fun q : ℚ => (q : ℂ)) (h.2.2.2.2.2.2 (P.ambient j) (P.source j)).2.symm

theorem at_level (hb : B.Inputs N) (hd : S.IsSemiFinite N d) (ht : 0 ≤ t)
    {a : X.Level V} {φ : T.Test} (ha : H.AtTest L V a d S N φ)
    (h : ram ⊆ V → AtShell B N d V t)
    (m : ∀ j ∈ B.E V, Nonempty (RestrictionMetric (B.source j) N))
    {g : Tests B} (hg : Matching B V φ g) :
    L t (includeLevel a) = endoscopic B V t g := by
  cases ha with
  | joint J S' φ' pairs trace =>
    have Q := HeckeCanonical.laws.{0,0,v,w}
    exact (Q.pairs Q.fixed Q.trace.regroup Q.trace.unit Q.trace.finite H J S' d hd a φ'
      pairs t (L t) (trace t ht)).2.2.trans (at_test hb hd pairs.good (h pairs.good) m pairs.unit hg)

omit [IsAffineHom X.G.X.hom] in
private theorem extend (hadm : P.system.Admissible) (hV : X.V ⊆ V)
    (a : X.Level V) (g : P.system.Tests) (hg : P.system.Matching V a g) :
    ∃ k : P.system.Tests, (∀ j, (P.M j).Matches (includeLevel a) (k j)) ∧
      ∀ j ∈ B.E V, k j = g j := by
  refine ⟨fun j => if j ∈ B.E V then g j else 0, ?_, fun j hj => by simp only [hj, ↓reduceIte]⟩
  intro j
  by_cases hj : j ∈ B.E V <;> simp only [hj, ↓reduceIte]
  · exact hg j hj
  · exact (hadm.inactive V hV a j hj).trans (map_zero _).symm

/-- A single shell suffices even for the identity on arbitrary global matches. -/
theorem comparison (ho : D.Inputs) (ha : P.system.Admissible)
    (hb : B.Inputs N) (hd : S.IsSemiFinite N d) (hc : P.Covers H N d L)
    (m : ∀ j, Nonempty (RestrictionMetric (B.source j) N)) (ht : 0 ≤ t)
    (h : ∀ V, X.V ⊆ V → ram ⊆ V → AtShell B N d V t) : P.Identity t (L t) := by
  have hs (j : B.J) : (P.system.Y j).Stable (P.forms t j) :=
    ho.stable _ (P.quasi j) t ht
  have hz (V) (hV : X.V ⊆ V) (a : X.Level V) (j : B.J) (hj : j ∉ B.E V) (g)
      (hg : (P.M j).Matches (includeLevel a) g) : P.forms t j g = 0 := by
    have he := hg.symm.trans (ha.inactive V hV a j hj)
    exact (hs j g 0 (he.trans (map_zero _).symm)).trans (map_zero _)
  have sum (f : X.D.space) (g : P.system.Tests) (hg : ∀ j, (P.M j).Matches f (g j)) :
      HasSum (fun j => P.system.iota j * P.forms t j (g j)) (L t f) := by
    obtain ⟨W, hW, a, rfl, φ, hp, y, hy, k, hk, hk'⟩ := hc f
    have he := at_level H hb hd ht hp (h W hW) (fun j _ => m j) hy
    have hsum : HasSum (fun j => P.system.iota j * P.forms t j (g j))
        (∑ j ∈ B.E W, P.system.iota j * P.forms t j (g j)) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by rw [hz W hW a j hj _ (hg j), mul_zero])
    suffices hw : (∑ j ∈ B.E W, P.system.iota j * P.forms t j (g j)) = L t (includeLevel a) by
      rw [← hw]
      exact hsum
    rw [he]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [weight P j, hs j _ (k j) ((hg j).symm.trans (hk j hj))]
    have Q := HeckeCanonical.laws.{r,u,v,w}
    exact congrArg (B.weight j * ·) (((Q.ordinary Q.trace Q.component Q.proper Q.dictionary D
      ho).1 _ _ _ (hk' j hj)).1 t ht)
  refine ⟨H.central, ?_, ?_, sum, hz, ?_⟩
  · ext z
    have he : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (H.central.le z.prop))
    rw [he, map_one]
    rfl
  · intro f
    obtain ⟨W, hW, a, rfl, _, _, _, _, g, hg, _⟩ := hc f
    obtain ⟨k, hk, _⟩ := extend P ha hW a g hg
    exact ⟨k, hk⟩
  · intro W hW a g hg
    obtain ⟨k, hk, he⟩ := extend P ha hW a g hg
    have ht' := sum _ k hk
    refine (ht'.unique (hasSum_sum_of_ne_finset_zero (s := B.E W) ?_)).trans ?_
    · intro j hj
      rw [hz W hW a j hj _ (hk j), mul_zero]
    · exact Finset.sum_congr rfl fun j hj => by rw [he j hj]

end HeckeMetric

/-- Twisted (3.2.3) from the scalar comparison on a single shell, with
the metric condition imposed along infinitesimal restriction. -/
def HeckeMetricStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S}
    {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A} (P : D.Twisted B)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {κ : Type} (H : HeckeLevi X E κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    (N : AdelicSpectralNorms T) (d : I → ℂ) (L : ℝ → X.D.space →ₗ[ℂ] ℂ),
    D.Inputs → P.system.Admissible → B.Inputs N → S.IsSemiFinite N d → P.Covers H N d L →
    (∀ j, Nonempty (RestrictionMetric (B.source j) N)) →
    P.Coefficients ∧
    (∀ t, 0 ≤ t → (∀ V, X.V ⊆ V → ram ⊆ V → HeckeMetric.AtShell B N d V t) →
      P.Identity t (L t)) ∧
    (B.SpectralIdentity d → ∀ R, (∀ t, 0 ≤ t → ExpandsAt X.V (L t) (R t)) →
      P.system.Stabilizes L R P.forms)

end Langlands.Stabilization.Global
