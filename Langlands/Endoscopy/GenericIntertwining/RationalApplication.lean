import Langlands.Endoscopy.GenericIntertwining.RationalChain

/-! # Normalized Whittaker equations from rational chains at the self-dual measure -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

open Filter InversionProduct Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u v z

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

attribute [local instance] pointCountable pointMeasurable pointBorel

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

local instance fieldTopology : TopologicalSpace E.field := (fieldData F E).topology
local instance fieldValuative : ValuativeRel E.field := (fieldData F E).valuativeRel
local instance fieldLocal : IsNonarchimedeanLocalField E.field := (fieldData F E).localField
local instance fieldMeasurable : MeasurableSpace E.field := borel _
local instance fieldBorel : BorelSpace E.field := ⟨rfl⟩

variable {G : GroupScheme (Spec (CommRingCat.of E.field))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of E.field))} {i : S.toGrp ⟶ G}
    {χ ξ : (Gm (Spec (CommRingCat.of E.field))).toGrp ⟶ G}
    {K : OpenSubgroup (RationalPoint E.field G.X)} {m : ℕ}
    {w : Lift (datum χ) (datum ξ)} {V : Type z} [AddCommGroup V] [Module ℂ V]
    {σ : SignedPermutation m}

open PairAssembly

variable {x : PairAssembly.{u,v} F E m} {d : Direction m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {g : Root m → List ShahidiGrade} {s : ℂ}
    {π : ℂ → Representation ℂ (datum χ).M V}
    {J R : ∀ z, ((datum χ).ind (π z)).IntertwiningMap ((datum ξ).ind (w.act (π z)))}

/-- In the convergence chamber use scalar coordinates with the self-dual
measure from the local factor data. An empty inversion product may use a
single operator carrying the entire parabolic. -/
def Chamber (i : S.toGrp ⟶ G) (K : OpenSubgroup (RationalPoint E.field G.X))
    (x : PairAssembly.{u,v} F E m) (d : Direction m) (σ : SignedPermutation m)
    (g : Root m → List ShahidiGrade) (y : w.LineEvaluations π J R) (s : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] s,
    let X : w.Segment y.χ V := ⟨π z, J z, y.Ω z, y.Ωw z⟩
    (σ = initial m ∧ X.Carried) ∨ ∃ C : RootEntries m E.field,
      C.scalar = x.μ.val ∧ Chain i K C (fun r => (x.line d r).shahidi x.lam (g r) (slope d r) z)
        y.χ V σ X

/-- Assemble the comparison with the Arthur scalar on the punctured line.
The grade matching is required only near the starting point. -/
theorem Chamber.comparison (L : Level i K) (hA : A.Decomposes l (x.line d))
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : Chamber i K x d σ g y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.Comparison y.K π J R (fun z => (y.Ω z).val) y.Ωw
      (fun z => (x.factors.table.coefficients d l z).prod) (x.factors.table.normalizer d l) s y.S := by
  refine ⟨hs, ?_, ?_, y.mero, (x.reduction d hA).rescale
    (J := fun z f => J z f) (R := fun z f => R z f) hn, y.regular⟩
  · filter_upwards [hg.coefficients, hr] with z hz hsteps
    rw [← hz]
    rcases hsteps with ⟨rfl, hc⟩ | ⟨C, -, hp⟩
    · have he' : l = [] := by
        simpa using he.trans (inversions_initial m)
      subst l
      exact hc.coefficient
    · exact fun f => hp.whittaker L hl he f
  · rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S

theorem Chamber.whittaker (L : Level i K) (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : Chamber i K x d σ g y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum χ).sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) :=
  (hr.comparison L hA hl he y hs hg hn).whittaker y.source (x.factors.table.limit d h.stable hl he)

/-- Apply the induction to the residual lift, then translate back to the
original model, keeping the normalizing scalar of the original parameter. -/
theorem Chamber.exceptional (L : Level i K) (ε : Conjugator (datum χ) (datum ξ)) (w : Lift (datum χ) (datum χ)) (π : ℂ → Representation ℂ (datum χ).M V)
    {J R : ∀ z, ((datum ξ).ind (ε.toLift.act (π z))).IntertwiningMap
      ((datum χ).ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ y.K) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : Chamber i K x d σ g y s)
    {B : ArthurLine (InversionField F E)} (hb : B.roots.Perm A.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum ξ).sections (ε.toLift.act (π z)),
      R z f = (B.scalar x.lam z)⁻¹ • J z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (y.Ω 0)
      (ε.target w (π 0) (y.Ωw 0)) := by
  have hn' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : (datum ξ).sections (ε.toLift.act (π z)),
      R z f = (A.scalar x.lam z)⁻¹ • J z f := by
    filter_upwards [ArthurLine.scalar_congr x.lam hb h₀ h₁ h₂, hn] with z eq hz
    rwa [← eq]
  have hc := ε.comparison w π (Ωε := y.Ω) hε (hr.comparison L hA hl he y hs hg hn')
  exact hc.exceptional hε y.source (x.factors.table.limit d h.stable hl he)

end RationalWeyl

end Langlands.Endoscopy.GenericIntertwining
