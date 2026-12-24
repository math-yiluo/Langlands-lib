import Langlands.Stabilization.Ordinary.Spectral.UnitaryExpansion
import Langlands.Stabilization.Ordinary.Spectral.InvariantTuple

/-! Componentwise unitary expansion on the same tests as the projected discrete trace. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry
open scoped Classical
open Langlands.Global Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

open InvariantRadius LeviInputs.Level

attribute [local instance] Presentation.affine GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  RationalTest.component_affine RationalTest.component_finiteType
  Langlands.TraceFormula.Ordinary.componentAffineHom Langlands.TraceFormula.Ordinary.componentFintype

universe w u v z
variable {F : Type} [Field F] [NumberField F]

theorem InvariantRadius.Presentation.identify_heq {a b : Presentation F} (h : a = b)
    (f : a.level.space) : HEq (Presentation.identify h f) f := by
  subst b
  exact HEq.rfl

private theorem discrete_transport
    {G G' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffine G'.X.left] [IsAffineHom G'.X.hom] [LocallyOfFiniteType G'.X.hom]
    {D : DiscreteComponent.{w} F G} {D' : DiscreteComponent.{w} F G'}
    {L : D.A.Level} {L' : D'.A.Level} {f : L.space} {f' : L'.space}
    (t : ℝ) (hG : G = G') (hD : HEq D D') (hL : HEq L L') (hf : HEq f f') :
    D.discreteAt t L f = D'.discreteAt t L' f' ∧
    (D.Estimated t (L.lift f) ↔ D'.Estimated t (L'.lift f')) := by
  subst G'
  cases eq_of_heq hD
  cases eq_of_heq hL
  cases eq_of_heq hf
  exact ⟨rfl, Iff.rfl⟩

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {L : D.Level}

/-- The operator comparisons use the invariant tuple's Levi maps and
the discrete system's ambient components. -/
structure UnitaryTuple (I : InvariantTuple.{w,u,v} L) (t : ℝ) where
  [measurable : ∀ i M, MeasurableSpace ((I.level i).Rep.{0} M)]
  series : ∀ i, UnitaryExpansion.{w,u,z} (I.level i) (I.spectra i) t
  descent : ∀ i N M h, (I.transforms i).phi N M h = (series i).ops.transforms.phi N M h
  component : ∀ i, HEq ((series i).labels.component (I.levis i).ambient) (D.component i)
  level : ∀ i, HEq ((series i).labels.level (I.levis i).ambient) (L.test i)

namespace UnitaryTuple

variable {I : InvariantTuple.{w,u,v} L} {t : ℝ} (U : UnitaryTuple.{w,u,v,z} I t)

def unitary : L.Tests →ₗ[ℂ] ℂ :=
  letI := U.measurable
  ∑ i : G.Index, (U.series i).unitary.comp (I.test i)

def weighted (f : L.Tests) : ℂ :=
  letI := U.measurable
  ∑ i : G.Index, (U.series i).weighted (I.test i f)

def induced (f : L.Tests) : ℂ :=
  letI := U.measurable
  ∑ i : G.Index, (U.series i).induced (I.test i f)

def TraceAt (f : L.Tests) : Prop :=
  letI := U.measurable
  ∀ i, (U.series i).TraceAt (I.test i f)

theorem unitary_apply (f : L.Tests) :
    U.unitary f = (letI := U.measurable
      ∑ i : G.Index, (U.series i).unitary (I.test i f)) := by
  rw [unitary, LinearMap.sum_apply]
  rfl

theorem weighted_eq (f : L.Tests) : I.atRadius t f - U.unitary f = U.weighted f := by
  let := U.measurable
  rw [I.atRadius_apply, U.unitary_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (U.series i).weighted_eq]
  simp only [invariantAt, invariantAtOn, U.descent]

theorem induced_eq (f : L.Tests) (he : L.Estimated t f) (htr : U.TraceAt f) :
    U.unitary f - discreteAt D L t f = U.induced f := by
  let := U.measurable
  rw [U.unitary_apply, discreteAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : HEq (I.test i f) (f i) := Presentation.identify_heq (I.sameLevel i) (f i)
  have hx := (OutsideData.componentTest_heq (U.series i).labels (I.levis i).ambient
    (I.test i f)).trans ht
  have h := discrete_transport (G := ((I.inputs i).group (I.levis i).ambient).G)
    (D := (U.series i).labels.component (I.levis i).ambient) (D' := D.component i)
    (L := (U.series i).labels.level (I.levis i).ambient) (L' := L.test i)
    t (congrArg Presentation.group (I.sameLevel i).symm) (U.component i) (U.level i) hx
  rw [← h.1]
  exact (U.series i).induced_eq _ (h.2.mpr (he i)) (htr i)

theorem expansion (f : L.Tests) (he : L.Estimated t f) (htr : U.TraceAt f) :
    I.atRadius t f = discreteAt D L t f + U.induced f + U.weighted f := by
  rw [← U.weighted_eq f, ← U.induced_eq f he htr]
  abel

end UnitaryTuple
end Langlands.Stabilization.Ordinary.Spectral
