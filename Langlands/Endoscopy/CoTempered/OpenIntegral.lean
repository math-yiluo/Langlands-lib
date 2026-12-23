import Langlands.Endoscopy.CoTempered.FullRegion

/-! # Rational normalization on an initial chamber -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Plancherel Plancherel.UnramifiedOperatorFamily
open Plancherel.StandardIntertwining MeasureTheory MeasureTheory.Measure Mixed
open Aubert.General Induction _root_.Topology
open scoped NNReal
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G]
namespace Series
variable {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}

omit [T2Space G] in
/-- Shrink the chamber to the nonzero locus of a normalization factor.
Its nonvanishing witness need not lie inside the original chamber. -/
theorem EntireTwists.meets (hA : A.EntireTwists) (closed : IsClosed (A.D.M : Set G))
    {Ω : Set (unramifiedCharacters A.ν)} (ho : IsOpen Ω) (hit : ∃ p, A.χ p ∈ Ω)
    (d : unramifiedRegularFunctions A.ν) (hd : ∃ p, d.val (A.χ p) ≠ 0) :
    ∃ x, ∀ᶠ p in 𝓝 x, A.χ p ∈ Ω ∩ {z | d.val z ≠ 0} := by
  have ha := hA.regular d
  have hopen := ho.preimage (hA.continuous closed)
  have witness : ∃ x, A.χ x ∈ Ω ∧ d.val (A.χ x) ≠ 0 := by
    by_contra! h
    obtain ⟨p, hp⟩ := hd
    obtain ⟨x, hx⟩ := hit
    apply hp
    exact ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => (0 : ℂ))
      analyticOnNhd_const isPreconnected_univ (Set.mem_univ x)
      ((hopen.eventually_mem hx).mono fun q hq => h q hq) (Set.mem_univ p)
  obtain ⟨x, hx, h⟩ := witness
  exact ⟨x, (hopen.eventually_mem hx).and ((ha x (Set.mem_univ _)).continuousAt.eventually_ne h)⟩

namespace WeylChange
variable (D : A.WeylChange B)
  [MeasurableSpace D.w.pullback.N] [BorelSpace D.w.pullback.N]
  [MeasurableSpace (A.D.N.subgroupOf D.w.pullback.N)]
  [BorelSpace (A.D.N.subgroupOf D.w.pullback.N)]
  [MeasurableSpace (QuotientSpace (U := A.D.N) D.w.pullback.N)]
  [BorelSpace (QuotientSpace (U := A.D.N) D.w.pullback.N)]
  (ρ : Measure (QuotientSpace (U := A.D.N) D.w.pullback.N))
  [IsLocallyFiniteMeasure ρ] [ρ.IsOpenPosMeasure]
  (μ : Measure D.w.pullback.N) (ι : Measure (A.D.N.subgroupOf D.w.pullback.N))
  [IsHaarMeasure μ] [μ.Regular] [IsMulRightInvariant μ]
  [IsHaarMeasure ι] [ι.Regular] [IsMulRightInvariant ι]
  (compat : QuotientIntegration.IsCompatible (A.D.N.subgroupOf D.w.pullback.N) μ ι ρ)
  (closed : IsClosed (A.D.M : Set G))
  (hA : A.EntireTwists)
  (reg : ∃ Ω : Set (unramifiedCharacters A.ν), IsOpen Ω ∧ (∃ p, A.χ p ∈ Ω) ∧
    FullRegion A.D.split A.D.closed D.w.pullback.split D.w.pullback.closed
      K A.compact A.closed D.closed A.iwasawa D.iwasawa A.projection D.projection
      ρ μ ι compat closed A.A A.ν A.continuous Ω)
  (a d : unramifiedRegularFunctions A.ν) (hd : ∃ p, d.val (A.χ p) ≠ 0)

/-- Form the normalized integral by choosing an initial neighborhood
where both the standard integral and the scalar fraction are defined. -/
def fromOpen : A.IntegralData B := by
  let Ω := reg.choose
  have hs := reg.choose_spec
  have chamber := hA.meets closed hs.1 hs.2.1 d hd
  have sub := FullRegion.restrict A.ν A.continuous hs.2.2 le_rfl
    (Δ := Ω ∩ {z | d.val z ≠ 0}) (fun _ hz => hz.1)
  exact IntegralData.ofFull D hA chamber.choose chamber.choose_spec sub.src sub.tgt
    ρ μ ι compat closed sub.sq sub.full sub.rat a d (fun z => z.property.2)

local notation "I₀" => fromOpen D ρ μ ι compat closed hA reg a d hd

theorem fromOpen_change : (I₀).change = D := rfl

theorem fromOpen_measure (z : (I₀).Ω) : ((I₀).J z).ν = ρ := rfl

theorem fromOpen_scalar (z : (I₀).Ω) : (I₀).scalar z = a.val z.val / d.val z.val := rfl

theorem fromOpen_nonzero (z : (I₀).Ω) : d.val z.val ≠ 0 := z.property.2

theorem fromOpen_integral (p : Parameters b k) (hp : A.χ p ∈ (I₀).Ω) (f : (A.induced p).Sec) :
    (I₀).arrow p f = (a.val (A.χ p) / d.val (A.χ p)) •
      B.D.map (D.identify p) (((I₀).J ⟨A.χ p, hp⟩).weyl f) := (I₀).integral p hp f

end WeylChange
end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
