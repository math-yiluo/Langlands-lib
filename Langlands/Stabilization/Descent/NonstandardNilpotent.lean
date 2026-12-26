import Langlands.Stabilization.Descent.NonstandardOrbital

/-! # Nilpotent support in local nonstandard transfer -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global GroupScheme Endoscopy.Weighted Endoscopy.Nonstandard
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie ContDiff _root_.Topology

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B}

/-- The ad-nilpotent cone, used here for semisimple groups. -/
def nilCone (A : LocalPin v) : Set A.lie :=
  {X | IsNilpotent (LieAlgebra.ad (Geometric.AtPlace F v) A.lie X)}

/-- Stable functionals vanishing on all tests supported off the nilpotent cone. -/
def nilDual {Q : Type} [AddCommGroup Q] [Module ℂ Q] (q : tests A →ₗ[ℂ] Q) :
    Submodule ℂ (Module.Dual ℂ Q) where
  carrier := {d | ∀ f : tests A, Disjoint (tsupport f.val) (nilCone A) → d (q f) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hf hg := fun f h => by rw [LinearMap.add_apply, hf f h, hg f h, add_zero]
  smul_mem' c _ hg := fun f h => by rw [LinearMap.smul_apply, hg f h, smul_zero]

/-- A continuous parameter detecting the nilpotent cone, with smooth
pullback for scalar cutoffs that vanish near zero. -/
structure NilParameter (A : LocalPin v) where
  val : A.lie → ℝ
  continuous : Continuous val
  vanishes : ∀ X, val X = 0 ↔ X ∈ nilCone A
  pullback : ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → (∀ᶠ z in 𝓝 (0 : ℝ), χ z = 0) →
    χ ∘ val ∈ smooth v A

/-- The parameter takes a common value on all rational orbits of a row. -/
def CommonParameter (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B)
    (p : NilParameter A) (q : NilParameter B) : Prop :=
  ∀ r : Row T dg dh, ∃ c : ℝ,
    (∀ i (g : rationalPoints A.group), p.val (g • r.left.point i) = c) ∧
    (∀ i (g : rationalPoints B.group), q.val (g • r.right.point i) = c)

def Data.NilIdentifies (D : Data T dg dh)
    (E : nilDual (A := A) D.left.classOf ≃ₗ[ℂ] nilDual (A := B) D.right.classOf) : Prop :=
  ∀ d (f : tests A) (g : tests B), Matches T dg dh f g →
    d.val (D.left.classOf f) = (E d).val (D.right.classOf g)

/-- The support restriction in MW VI.5.6 (5) under the common parameter hypothesis. -/
def NonstandardNilpotentStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A B : LocalPin v)
    (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B) (D : Data T dg dh)
    (p : NilParameter A) (q : NilParameter B), CommonParameter T dg dh p q →
    ∀ e, D.Identifies e →
      (∀ f : tests A, Disjoint (tsupport f.val) (nilCone A) →
        ∃ g : tests B, Disjoint (tsupport g.val) (nilCone B) ∧ Matches T dg dh f g) ∧
      (∀ g : tests B, Disjoint (tsupport g.val) (nilCone B) →
        ∃ f : tests A, Disjoint (tsupport f.val) (nilCone A) ∧ Matches T dg dh f g) ∧
      ∃! E, D.NilIdentifies E

end Langlands.Stabilization.Descent.Nonstandard.Local
