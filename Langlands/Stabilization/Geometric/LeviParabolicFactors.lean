import Langlands.Stabilization.Geometric.LeviParabolicHaar
import Langlands.Stabilization.Geometric.UnipotentParabolicLevels

/-! # Parabolic integration at the original set of places -/

noncomputable section

open Langlands.Global Langlands.HaarModulus MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent GeometricTests
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}

namespace LeviInduction

variable (I : LeviInduction A)

abbrev targetAt (i : I.M.G.Index) := A.Z.domain A.V (A.G.indices A.V (I.embedding.index i))
abbrev sourceAt (i : I.M.G.Index) := I.M.Z.domain I.M.V (I.M.G.indices I.M.V i)

/-- Choices for induction indexed just by the source component. The scale on
its radical must be the one used for the constant term. -/
structure Integration where
  R : ∀ i, I.embedding.RationalParabolic i
  K : ∀ i, Subgroup (I.targetAt i)
  compact : ∀ i, IsCompact (K i : Set (I.targetAt i))
  iwasawa : ∀ i (x : I.targetAt i), ∃ p : (R i).parabolicGroup A.Z A.V,
    ∃ k ∈ K i, p.val * k = x
  du : ∀ i, Measure ((R i).radicalGroup A.Z A.V)
  haarU : ∀ i, (du i).IsHaarMeasure

namespace Integration

variable {I} (D : I.Integration) (h : UnipotentRadicalCellsStatement.{u})
    (i : I.M.G.Index)

/-- Probability Haar on the compact factor. -/
def dk : Measure (D.K i) :=
  letI : CompactSpace (D.K i) := isCompact_iff_compactSpace.mp (D.compact i)
  haarMeasure ⊤

theorem dk_univ : D.dk i Set.univ = 1 := by
  let : CompactSpace (D.K i) := isCompact_iff_compactSpace.mp (D.compact i)
  have e := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (D.K i)))
  rw [TopologicalSpace.PositiveCompacts.coe_top] at e
  exact e

/-- The parabolic data on the target component with the full ambient Levi. -/
def factors (h : UnipotentRadicalCellsStatement.{u}) : ParabolicFactors (I.targetAt i) := by
  letI : CompactSpace (D.K i) := isCompact_iff_compactSpace.mp (D.compact i)
  letI : LocallyCompactSpace (I.embedding.ambientLevi A.Z A.V i) :=
    (I.embedding.closed_ambientLevi A.Z A.V i).locallyCompactSpace
  letI : LocallyCompactSpace ((D.R i).radicalGroup A.Z A.V) :=
    ((D.R i).closed_radicalGroup A.Z A.V).locallyCompactSpace
  exact {
    P := (D.R i).parabolicGroup A.Z A.V
    M := I.embedding.ambientLevi A.Z A.V i
    U := (D.R i).radicalGroup A.Z A.V
    K := D.K i
    decomp := (D.R i).decomposition A.Z A.V h A.T.arch
    continuous := (D.R i).continuous_projection A.Z A.V h A.T.arch
    closed := (D.R i).closed_parabolicGroup A.Z A.V
    compact := D.compact i
    iwasawa := D.iwasawa i
    modM := I.embedding.ambientLevi_modular A.Z A.V i
    modU := (D.R i).radicalGroup_modular A.Z A.V
    dg := haar
    rightG := A.Z.domain_right_invariant A.V _ haar
    du := D.du i
    dk := D.dk i
    haarU := D.haarU i
    haarK := isHaarMeasure_haarMeasure _ }

/-- The inclusion in the full Levi of the target height domain. -/
def inclusion : I.sourceAt i →* I.embedding.ambientLevi A.Z A.V i :=
  (I.center.comparison i _ A.T.arch rfl I.places).e

/-- The constant term integral on the whole component, before passage to
unipotent orbital integrals. -/
def value (h : UnipotentRadicalCellsStatement.{u}) (f : A.T.space) (a : I.sourceAt i) : ℂ :=
  letI := (D.factors i h).compactU
  let δ := restrictCharacter (D.factors i h).U (D.factors i h).M
    (D.factors i h).decomp.levi_le_normalizer
  ((NNReal.sqrt (δ (inclusion i a) : ℝ≥0) : ℝ) : ℂ) *
    ∫ u : (D.R i).radicalGroup A.Z A.V, ∫ k : D.K i,
      f.val ⟨A.G.indices A.V (I.embedding.index i),
        k.val⁻¹ * ((inclusion i a).val * u.val) * k.val⟩ ∂D.dk i ∂D.du i

variable {B : Type u} (Q : UnipotentSeries I.M.D B) (y : B)

def parabolic (h : UnipotentRadicalCellsStatement.{u}) : I.Parabolic Q y :=
  I.parabolicOfLevi Q y (D.factors (Q.P.rep y).i h) rfl

def model : (D.parabolic Q y h).RadicalModel := by
  let R := D.R (Q.P.rep y).i
  exact ⟨R.P,R.U,R.p,R.l,R.j,R.parabolic,R.levi,R.comp,R.radical,
    R.radical_image A.Z A.V h A.T.arch⟩

theorem integralFormula (hn : ∀ i f, ∃ g, I.constantTerm f g ∧ ∀ a : I.sourceAt i,
    g.val ⟨I.M.G.indices I.M.V i,a⟩ = D.value i h f a) :
    (D.parabolic Q y h).IntegralFormula := by
  refine ⟨D.dk_univ (Q.P.rep y).i,fun f => ?_⟩
  exact hn (Q.P.rep y).i f

end Integration
end LeviInduction

namespace CoefficientSystem.Resolved.RawFamilies

variable [DecidableEq (Place F)] {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    (H : X.RawFamilies) (hl : UnipotentRawLiftsStatement.{u,v,w,r,u})

/-- Use a single system of parabolic integration coordinates per Levi and
component simultaneously for all the raw unipotent representatives. -/
def parabolics (L : X.LeviData A) [PartialOrder L.L.Index]
    (reps : A.G.UnipotentRepresentatives A.V) (h : UnipotentRadicalCellsStatement.{u})
    (D : ∀ j, (L.L.levi j).Integration)
    (hn : ∀ j i f, ∃ g, (L.L.levi j).constantTerm f g ∧ ∀ a : (L.L.levi j).sourceAt i,
      g.val ⟨(L.L.levi j).M.G.indices (L.L.levi j).M.V i,a⟩ = (D j).value i h f a) :
    H.Parabolics hl A where
  L := L
  representatives := reps
  factors j b := (D j).parabolic (H.series hl (L.member j)) b h
  algebraic j b := (D j).model h (H.series hl (L.member j)) b
  normalized j b := (D j).integralFormula h (H.series hl (L.member j)) b (hn j)

end CoefficientSystem.Resolved.RawFamilies
end Langlands.Stabilization.Geometric
