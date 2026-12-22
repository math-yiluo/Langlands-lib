import Langlands.Stabilization.Descent.ComponentLift
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Neighborhoods

/-! # Character cancellation for the functions of recollement in MW VI.6.10 -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Filter Topology

/-- `W` and `P v` are global and local representatives. `compare` and `twist`
compare them modulo the allowed local Levi factors, in the groups `C v`.
The comparison on connected global lifts factors through localization. -/
structure CentreAssociation {V : Type*} (c : ComponentDiagram V) where
  W : Type
  [globalGroup : CommGroup W]
  B : Type
  [labelGroup : CommGroup B]
  P : V → Type
  [representatives : ∀ v, CommGroup (P v)]
  C : V → Type
  [comparisons : ∀ v, CommGroup (C v)]
  Q : V → Type
  [parameters : ∀ v, CommGroup (Q v)]
  label : W →* B
  parameter : ∀ v, P v →* Q v
  compare : W →* ∀ v, C v
  twist : ∀ v, P v →* C v
  lift : c.Z →* W
  reduce : ∀ v, c.H₀ v →* C v
  commute : ∀ z v, compare (lift z) v = reduce v (c.loc z v)
  levi : ∀ v (t : c.L₀ v), reduce v (Subgroup.inclusion (c.le_fixed v) t) = 1

attribute [instance] CentreAssociation.globalGroup CentreAssociation.labelGroup
  CentreAssociation.representatives CentreAssociation.comparisons CentreAssociation.parameters

namespace CentreAssociation

variable {V : Type*} {c : ComponentDiagram V} (d : CentreAssociation c)

/-- Pairs satisfying all the local factorizations of a global representative. -/
def pairs : Subgroup (d.W × (∀ v, d.P v)) where
  carrier := {p | ∀ v, d.compare p.1 v = d.twist v (p.2 v)}
  one_mem' := by intro v; simp
  mul_mem' := by
    intro a b ha hb v
    simp only [Prod.fst_mul, map_mul, Pi.mul_apply, Prod.snd_mul, ha v, hb v]
  inv_mem' := by
    intro a ha v
    simp only [Prod.fst_inv, map_inv, Pi.inv_apply, Prod.snd_inv, ha v]

/-- The range of this projection is the group of global translations. -/
def translation : d.pairs →* d.B :=
  d.label.comp ((MonoidHom.fst _ _).comp d.pairs.subtype)

/-- The range of this projection is the group of associated families. -/
def family : d.pairs →* ∀ v, d.Q v :=
  MonoidHom.pi fun v => (d.parameter v).comp
    ((Pi.evalMonoidHom _ v).comp ((MonoidHom.snd _ _).comp d.pairs.subtype))

/-- Local comparison with a connected fixed centre element, allowing a
change of representatives within a parameter class. -/
def Adjustable (q : ∀ v, d.Q v) : Prop :=
  ∀ v, ∃ (p : d.P v) (y : c.H₀ v), d.parameter v p = q v ∧ d.twist v p = d.reduce v y

/-- Product of the local characters evaluated on the family of norm classes. -/
def normCharacter [Fintype V] {E : V → Type} [∀ v, CommGroup (E v)]
    (dual : ∀ v, d.Q v →* (E v →* ℂˣ)) (e : ∀ v, E v) : (∀ v, d.Q v) →* ℂˣ where
  toFun q := ∏ v, dual v (q v) (e v)
  map_one' := by simp
  map_mul' := by intro a b; simp [Finset.prod_mul_distrib]

end CentreAssociation

/-- The two cancellations in MW VI.6.10, at (26) and (28), under the
respective character formulas and local detection hypotheses. -/
def RecollementSumStatement : Prop :=
  ∀ {V : Type*} [Fintype V] {c : ComponentDiagram V} (d : CentreAssociation c)
    [Fintype d.translation.range], Function.Surjective c.assemble →
    (∀ (χ : (∀ v, d.Q v) →* ℂˣ) (f : d.translation.range → ℂ),
      (∀ p, f (d.translation.rangeRestrict p) = (χ (d.family p) : ℂ)) →
      (∃ q, d.Adjustable q ∧ χ q ≠ 1) → ∑ z, f z = 0) ∧
    ((∀ q, d.Adjustable q) → Function.Surjective d.family ∧
      ∀ [Fintype (∀ v, d.Q v)] {E : V → Type} [∀ v, CommGroup (E v)] [∀ v, Finite (E v)]
        (dual : ∀ v, d.Q v →* (E v →* ℂˣ)), (∀ v, Function.Surjective (dual v)) →
      ∀ {X : Type*} [TopologicalSpace X] (ε : X) (stable : X → X → Prop)
        (N : X → ∀ v, E v) (f : d.translation.range → X → ℂ),
        (∀ x y, stable x y → N x = N y) → (∀ᶠ x in 𝓝 ε, N x = N ε) →
        (∃ v, N ε v ≠ 1) →
        (∀ p x, f (d.translation.rangeRestrict p) x =
          (d.normCharacter dual (N x) (d.family p) : ℂ)) →
        ∃ U ∈ 𝓝 ε, (∀ x ∈ U, ∀ y, stable x y → y ∈ U) ∧
          ∀ x ∈ U, (∑ z, f z x) = ∑ q, (d.normCharacter dual (N x) q : ℂ) ∧
            (∑ q, (d.normCharacter dual (N x) q : ℂ)) = 0)

end Langlands.Stabilization.Descent
