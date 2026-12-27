import Langlands.Endoscopy.CoTempered.InitialConnected
import Langlands.Endoscopy.CoTempered.InitialProductSum

/-! # The connected Levi image from two rational factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep GeneralLinear
open Aubert.General Aubert.General.RationalPointFamily GroupScheme Group.RelativeWeylIndexing
open scoped Classical CategoryTheory.MonObj

universe t v k i g r o u
set_option maxHeartbeats 3000000

namespace InitialProduct
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (D : LocalGroup.RationalChart F)

/-- The standard parabolic family of a rational chart. -/
def standard : Family.{g,max (g+1) r,g} D.X D.Roots where
  P := parabolic D.i D.ν
  M := levi D.i D.ν
  U := unipotent D.i D.ν
  h := isSemidirectDecomposition_of_standardCocharacterStatement D.i D.ν standardCocharacter
    D.reductive D.maximal D.generic
  closed := canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic
  finite := canonicalStandardParabolicFiniteLength.{g,r} D.reductive D.i D.ν D.maximal D.generic
    dynamicInductionFiniteLength dynamicJacquetFiniteLength

/-- The restrictions of the standard subgroups inside the given rational Levi. -/
def restricted (J : Finset D.Roots) :
    letI := (canonicalStandardLevi_isClosed D.i D.ν J).locallyCompactSpace
    Family.{g,max (g+1) r,g} (levi D.i D.ν J) J := by
  letI := (canonicalStandardLevi_isClosed D.i D.ν J).locallyCompactSpace
  let cl := canonicalStandardUnipotent_isClosed D.reductive D.i D.ν D.maximal D.generic
  exact {
    P := fun I => (parabolic D.i D.ν (leviIndex J I)).subgroupOf (levi D.i D.ν J)
    M := fun I => (levi D.i D.ν (leviIndex J I)).subgroupOf (levi D.i D.ν J)
    U := fun I => (unipotent D.i D.ν (leviIndex J I)).subgroupOf (levi D.i D.ν J)
    h := isSemidirectDecomposition_in_levi D.i D.ν standardLeviIntersection D.reductive
      D.maximal D.generic J
    closed := fun I => (cl (leviIndex J I)).preimage continuous_subtype_val
    finite := standardLeviParabolicFiniteLength.{g,r} D.i D.ν standardLeviIntersection D.reductive
      D.maximal D.generic cl (standardParabolic_isClosed_of_standardCocharacterStatement
        D.i D.ν standardCocharacter D.reductive D.maximal D.generic) J
      (canonicalStandardLevi_isClosed D.i D.ν J)
      (canonicalStandardLeviProjection_continuous D.reductive D.i D.ν D.maximal D.generic J)
      (canonicalStandardLeviUnipotent_isLimitOfCompactSubgroups D.reductive D.i D.ν D.maximal
        D.generic J)
      (canonicalStandardLeviInduction_preservesFiniteLength D.reductive D.i D.ν D.maximal
        D.generic dynamicInductionFiniteLength J)
      (canonicalStandardLeviJacquet_preservesFiniteLength D.reductive D.i D.ν D.maximal
        D.generic dynamicInductionFiniteLength dynamicJacquetFiniteLength J) }
end InitialProduct
open InitialProduct

/-- In matched product coordinates a cuspidal general linear factor stays fixed
and the residual label goes to its connected Aubert dual, up to sign on classes. -/
def InitialImageStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H H' : B.C.G} {m : ℕ} (D C R : LocalGroup.RationalChart F)
    (e : D.X ≃ₜ* (B.Y.group H).X) (J : Finset D.Roots)
    (P : TableLevi B E H H' m) (h : InitialChart.Match D e J P)
    (a : C.X ≃ₜ* GeneralLinear m E) (b : R.X ≃ₜ* (B.Y.group H').X)
    (hc : ∀ x, x ∈ (B.Y.group H').identity)
    (q : levi D.i D.ν J ≃ₜ* (C.X × R.X)) (s : Finset J ≃ Finset C.Roots × Finset R.Roots),
    letI := (canonicalStandardLevi_isClosed D.i D.ν J).locallyCompactSpace
    Splits (standard.{g,r} C) (standard.{g,r} R) (restricted.{g,r} D J) q s →
    (∀ x, h.coords x = (a (q x).1, b (q x).2)) →
    ∀ (Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear m E)) (τ : B.S.Irr H'),
      Y.IsIrreducible →
      (∀ I : Finset C.Roots, I ≠ Finset.univ → _root_.CategoryTheory.Limits.IsZero
        ((jacquetFunctor ((standard.{g,r} C).h I) ((standard.{g,r} C).closed I)).obj
          (SmoothRep.pullback a Y))) →
      h.Image Y τ ((R.atGroup b hc).dual τ)

end Langlands.Endoscopy.CoTempered
