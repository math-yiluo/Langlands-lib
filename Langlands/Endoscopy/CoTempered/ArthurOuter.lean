import Langlands.Endoscopy.CoTempered.ArthurAveraging
import Langlands.Endoscopy.CoTempered.ArthurTensor

/-! # Comparing the outer reflection on a summand and a refined induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining

universe g r r' u u'

namespace ArthurAction

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {U : Type u} [AddCommGroup U] [Module ℂ U]
    {U' : Type u'} [AddCommGroup U'] [Module ℂ U']
    {a : Module.End ℂ U} {b : Module.End ℂ U'}

/-- The two measures, lines and extensions of the outer reflection, together
with the formula for reading the input of the coarser induction in the finer one. -/
structure Refines (X : ArthurAction.{g,r,u} G a) (Y : ArthurAction.{g,r',u'} G b)
    (i : U' →ₗ[ℂ] U) where
  compact : X.C.K ≤ Y.C.K
  parabolic : X.D.P ≤ Y.D.P
  direction : ∀ q : X.D.P, X.C.direction (X.D.split.projection q) =
    Y.C.direction (Y.D.split.projection ⟨q, parabolic q.property⟩)
  p : X.D.P
  rep : X.w.rep⁻¹ = p.val * Y.w.rep⁻¹
  radical : Y.D.N ≤ X.D.N
  ι : Y.w.domain → X.w.domain
  quotient : ∀ v : Y.D.N, ι (Quotient.mk _ v) =
    Quotient.mk _ (Subgroup.inclusion radical v)
  matchLine : X.C.MatchesWeyl Y.C ι X.c Y.c
  stable : Y.C.Stable
  e : Y.V →ₗ[ℂ] X.V
  input : ∀ f x, X.value x (i f) = e (Y.value x f)
  extension : ∀ v, X.extension (X.correction p (e v)) = e (Y.extension v)

end ArthurAction

/-- The map reading a summand in the refined induction commutes with the
regular normalized self-operators of the outer reflection. -/
def ArthurOuterStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {U : Type u} [AddCommGroup U] [Module ℂ U]
    {U' : Type u'} [AddCommGroup U'] [Module ℂ U']
    {a : Module.End ℂ U} {b : Module.End ℂ U'}
    {X : ArthurAction.{g,r,u} G a} {Y : ArthurAction.{g,r',u'} G b} {i : U' →ₗ[ℂ] U},
    X.Refines Y i → ∀ f, a (i f) = i (b f)

end Langlands.Endoscopy.CoTempered
