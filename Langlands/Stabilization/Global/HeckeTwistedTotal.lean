import Langlands.Stabilization.Global.HeckeFromMW

/-! # Summation on the twisted side with independent choices of transfers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeDiagram
open Spectral.AdelicTwist.Stability

universe r u v w
namespace HeckeTwistedTotal

abbrev Radius := {t : ℝ // 0 ≤ t}

variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A} {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
  {N : AdelicSpectralNorms T} {d : I → ℂ} {U : P.ComparisonData N d}
  (A₀ : U.Comparison) (f : X.D.space)

/-- A matching MW test for each datum, with no common level required. -/
def Sources (g : Tests B) : Prop :=
  ∀ j, ∃ V, (B.source j).tests.IsMatch V (A₀.e f) (g j)

/-- Allow a different matching Hecke representative on every shell. -/
def Matches (P : D.Twisted B) (f : X.D.space) (y : Radius → P.system.Tests) : Prop :=
  ∀ t j, (P.M j).Matches f (y t j)

def entry (P : D.Twisted B) (y : Radius → P.system.Tests) (p : B.J × Radius) : ℂ :=
  P.system.iota p.1 * P.forms p.2.val p.1 (y p.2 p.1)

theorem exists_sources : ∃ g, Sources A₀ f g := by
  have h : ∀ j, ∃ g V, (B.source j).tests.IsMatch V (A₀.e f) g := by
    intro j
    obtain ⟨V, g, hg⟩ := ((HeckeCanonical.laws.{r,u,v,w}).transfer (B.source j).tests
      (B.source j).norms (B.source j).stable (U.endoscopy.each j).induction (A₀.e f)).1.exists
    exact ⟨g, V, hg⟩
  exact Classical.axiomOfChoice h

include A₀ in
theorem exists_matches : ∃ y, Matches P f y := by
  obtain ⟨y, hy⟩ := (A₀.identity 0 le_rfl).existence f
  exact ⟨fun _ => y, fun _ => hy⟩

variable {A₀ f} (hc : U.Conclusion) {g : Tests B} (hg : Sources A₀ f g)
  {y : Radius → P.system.Tests} (hy : Matches P f y)

include hc hg hy in
theorem source (j : B.J) :
    (∀ t : Radius, P.forms t.val j (y t j) = (sourceTest B j (g j)).atSize t.val) ∧
    HasSum (fun t : Radius => P.forms t.val j (y t j))
      ((B.source j).spectrum.trace (B.source j).stable (g j)) := by
  obtain ⟨V, hv⟩ := hg j
  obtain ⟨z, hz, ha⟩ := hc.2.1 j f (A₀.e f) (A₀.evaluation f).same V (g j) hv
  let L := HeckeCanonical.laws.{r,u,v,w}
  have h := (L.ordinary L.trace L.component L.proper L.dictionary D U.ordinary).1 _ _ _ ha
  have eq (t : Radius) : D.residual (P.site j) t.val z = P.forms t.val j (y t j) :=
    U.ordinary.stable (P.site j) (P.quasi j) t.val t.property z (y t j)
      (hz.symm.trans (hy t j))
  exact ⟨fun t => (eq t).symm.trans (h.1 t.val t.property),
    h.2.congr_fun fun t => (eq t).symm⟩

include hc hg hy in
theorem joint : Summable (entry P y) := by
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun p => norm_nonneg (entry P y p))).mpr ⟨?_, ?_⟩
  · intro j
    exact (((source hc hg hy j).2.summable).mul_left (P.system.iota j)).norm
  · obtain ⟨V, hv, a, ha⟩ := ((eventually_ge_atTop X.V).and
      (X.eventually_atLevel (HeckeCanonical.laws.{r,u,v,w}).levels f)).exists
    refine summable_of_hasFiniteSupport ((B.E V).finite_toSet.subset ?_)
    intro j hj
    by_contra hn
    apply hj
    change (∑' t : Radius, ‖entry P y (j,t)‖) = 0
    refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans tsum_zero
    intro t
    have hm : (P.M j).Matches (includeLevel a) (y t j) := by
      rw [ha]
      exact hy t j
    have hz := (A₀.identity t.val t.property).support V hv a j hn (y t j) hm
    simp only [entry, hz, mul_zero, norm_zero]

/-- Both iterated sums and the joint sum, evaluated on one ambient test. -/
structure Result (A₀ : U.Comparison) (f : X.D.space) (g : Tests B)
    (y : Radius → P.system.Tests) : Prop where
  same : S.trace d (A₀.e f) = B.distribution (A₀.e f)
  rows : ∀ j, (∀ t : Radius, P.forms t.val j (y t j) = (sourceTest B j (g j)).atSize t.val) ∧
    HasSum (fun t : Radius => P.forms t.val j (y t j))
      ((B.source j).spectrum.trace (B.source j).stable (g j))
  columns : ∀ t : Radius, HasSum (fun j => entry P y (j,t)) (A₀.L t.val f)
  radii : HasSum (fun t : Radius => A₀.L t.val f) (S.trace d (A₀.e f))
  all : HasSum (entry P y) (S.trace d (A₀.e f))
  data : HasSum (fun j => B.weight j * (B.source j).spectrum.trace (B.source j).stable (g j))
    (S.trace d (A₀.e f))

include hc hg hy in
theorem result : Result A₀ f g y := by
  have col (t : Radius) : HasSum (fun j => entry P y (j,t)) (A₀.L t.val f) :=
    (A₀.identity t.val t.property).sum f (y t) (hy t)
  have hs := (joint hc hg hy).hasSum
  have hr : HasSum (fun t : Radius => A₀.L t.val f) (∑' p, entry P y p) :=
    ((Equiv.prodComm Radius B.J).hasSum_iff.mpr hs).prod_fiberwise col
  have ht := (A₀.evaluation f).total
  have hall : HasSum (entry P y) (S.trace d (A₀.e f)) := (hr.unique ht) ▸ hs
  refine ⟨congrFun hc.2.2.2.2.1 _, source hc hg hy, col, ht, hall, hall.prod_fiberwise ?_⟩
  intro j
  have hw : P.system.iota j = B.weight j := (hc.2.2.1.2 j).2.2.2.2
  rw [← hw]
  exact (source hc hg hy j).2.mul_left (P.system.iota j)

end HeckeTwistedTotal

/-- The full trace comparison obtained by summing the twisted stabilization
at each radius. Each source may use its own MW level. -/
def HeckeTwistedTotalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d),
    U.Conclusion → ∀ (A₀ : U.Comparison) (f : X.D.space),
      (∃ g, HeckeTwistedTotal.Sources A₀ f g) ∧ (∃ y, HeckeTwistedTotal.Matches P f y) ∧
      ∀ g, HeckeTwistedTotal.Sources A₀ f g → ∀ y, HeckeTwistedTotal.Matches P f y →
        HeckeTwistedTotal.Result A₀ f g y

end Langlands.Stabilization.Global
