import Langlands.Endoscopy.CoTempered.IntegralSeries
import Langlands.Endoscopy.CoTempered.MatchedReorder
import Langlands.Representation.Plancherel.CompactIntertwiningComposition

/-! # Full-domain compact integrals as mixed arrows -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series
open GenericIntertwining Plancherel Plancherel.UnramifiedOperatorFamily
open Plancherel.StandardIntertwining MeasureTheory MeasureTheory.Measure Mixed
open Aubert.General _root_.Topology
open scoped NNReal

universe g r i v w
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section
variable {M : Type g} [Group M] [TopologicalSpace M]
  {I : Type i} {ν : I → (M →* ℝ≥0ˣ)} {Ω : Set (unramifiedCharacters ν)}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
  {T : Ω → V →ₗ[ℂ] W}

/-- Extend a cleared family on a basis, keeping its specified denominator.
The polynomial extensions of the basis vectors need not be unique. -/
def extendCompact (d : unramifiedRegularFunctions ν) (hd : ∀ z : Ω, d.val z.val ≠ 0)
    (h : IsPolynomialOperatorOn Ω (fun z => d.val z.val • T z)) :
    RationalOperatorContinuationData Ω T := by
  let B := Module.Free.chooseBasis ℂ V
  let P := fun j => polynomialExtension (h (B j))
  refine ⟨d, hd, fun z => B.constr ℂ (fun j => (P j).values z), ?_, ?_⟩
  · intro v
    simp only [Module.Basis.constr_apply, Finsupp.sum]
    exact IsPolynomialOn.sum (B.repr v).support
      (f := fun j z => B.repr v j • (P j).values z.val)
      (fun j _ => (P j).polynomial.linearMap (B.repr v j • LinearMap.id))
  · intro z
    exact B.constr_eq ℂ (fun j => (P j).agrees z)

end

namespace IntegralData
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K} (D : A.WeylChange B)
  (hA : A.EntireTwists) {Ω : Set (unramifiedCharacters A.ν)}
  (x : Parameters b k) (hx : ∀ᶠ p in 𝓝 x, A.χ p ∈ Ω)
  [MeasurableSpace D.w.pullback.N] [BorelSpace D.w.pullback.N]
  [MeasurableSpace (A.D.N.subgroupOf D.w.pullback.N)]
  [BorelSpace (A.D.N.subgroupOf D.w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := A.D.N) D.w.pullback.N)]
  [BorelSpace (QuotientSpace (U := A.D.N) D.w.pullback.N)]
  (src : IsUnimodularModulus A.D.N A.D.closed)
  (tgt : IsUnimodularModulus D.w.pullback.N D.w.pullback.closed)
  (ν : Measure (QuotientSpace (U := A.D.N) D.w.pullback.N))
  [IsLocallyFiniteMeasure ν] [ν.IsOpenPosMeasure]
  (μ : Measure D.w.pullback.N) (ι : Measure (A.D.N.subgroupOf D.w.pullback.N))
  [IsHaarMeasure μ] [μ.Regular] [IsMulRightInvariant μ]
  [IsHaarMeasure ι] [ι.Regular] [IsMulRightInvariant ι]
  (compat : QuotientIntegration.IsCompatible (A.D.N.subgroupOf D.w.pullback.N) μ ι ν)
  (closed : IsClosed (A.D.M : Set G))
  (sq : SquaredModulusCompatibility A.D.split A.D.closed D.w.pullback.split D.w.pullback.closed)
  (full : ∀ z : Ω, domain A.D.split A.D.closed D.w.pullback.N
    (A.A.twist z.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker A.ν z.val)) ν = ⊤)
  (rat : StandardCompactRationalOn A.D.split A.D.closed src K A.closed A.compact A.iwasawa
    A.ν A.continuous A.projection D.w.pullback.split D.w.pullback.closed tgt D.closed
    D.iwasawa D.projection ν μ ι compat closed sq Ω A.A full)
  (a d : unramifiedRegularFunctions A.ν) (hd : ∀ z : Ω, d.val z.val ≠ 0)

/-- Use a prescribed clearing function for the unnormalized integral.
The scalar fraction contributes a further factor to the denominator. -/
def ofFullCleared (c : unramifiedRegularFunctions A.ν)
    (hc : ∀ z : Ω, c.val z.val ≠ 0)
    (poly : IsPolynomialOperatorOn Ω (fun z => c.val z.val •
      standardCompactOperator A.D.split A.D.closed src K A.closed A.compact A.iwasawa
        A.ν A.continuous A.projection D.w.pullback.split D.w.pullback.closed tgt D.closed
        D.iwasawa D.projection ν μ ι compat closed sq z.val A.A (full z))) :
    A.IntegralData B :=
  ofRatio D hA x hx
    (fun z => StandardIntegral.ofFull src tgt ν μ ι compat closed sq _ (full z))
    (extendCompact c hc poly) a d hd

/-- Use the full-domain integral and its compact rationality on a
character set containing the image of an initial neighborhood. -/
def ofFull : A.IntegralData B :=
  ofFullCleared D hA x hx src tgt ν μ ι compat closed sq full a d hd
    rat.choose rat.choose_spec.1 rat.choose_spec.2

theorem ofFull_den (p : Parameters b k) :
    (ofFull D hA x hx src tgt ν μ ι compat closed sq full rat a d hd).rational.den p =
      rat.choose.val (A.χ p) * d.val (A.χ p) := rfl

theorem ofFull_integral (p : Parameters b k) (hp : A.χ p ∈ Ω) (f : (A.induced p).Sec) :
    (ofFull D hA x hx src tgt ν μ ι compat closed sq full rat a d hd).arrow p f =
      (a.val (A.χ p) / d.val (A.χ p)) • B.D.map (D.identify p)
        ((StandardIntegral.ofFull (w := D.w) src tgt ν μ ι compat closed sq _
          (full ⟨_, hp⟩)).weyl f) :=
  (ofFull D hA x hx src tgt ν μ ι compat closed sq full rat a d hd).integral p hp f

end IntegralData
end Langlands.Endoscopy.CoTempered.MainDiagram.Series
