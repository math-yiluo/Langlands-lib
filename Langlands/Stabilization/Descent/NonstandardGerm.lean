import Langlands.Stabilization.Descent.NonstandardNilpotent

/-! # Orbital matching near the nilpotent fibre -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global GroupScheme Endoscopy.Weighted Endoscopy.Nonstandard Filter
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie _root_.Topology

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B}

def Row.AtValue (r : Row T dg dh) (p : NilParameter A) (q : NilParameter B) (c : ℝ) : Prop :=
  (∀ i (g : rationalPoints A.group), p.val (g • r.left.point i) = c) ∧
  (∀ i (g : rationalPoints B.group), q.val (g • r.right.point i) = c)

namespace Data

variable (D : Data T dg dh) (p : NilParameter A) (q : NilParameter B)

/-- A single neighborhood of zero works for all orbital rows. -/
def MatchesNear (f : tests A) (g : tests B) : Prop :=
  ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    D.left.orbital r f = D.right.orbital r g

/-- Classes whose second orbital integrals vanish as germs. -/
def germKernel : Submodule ℂ D.right.Q where
  carrier := {x | ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    D.right.eval r x = 0}
  zero_mem' := Eventually.of_forall fun _ _ _ => map_zero _
  add_mem' := by
    intro _ _ hx hy
    filter_upwards [hx, hy] with _ h₁ h₂
    intro r hr
    rw [map_add, h₁ r hr, h₂ r hr, add_zero]
  smul_mem' := by
    intro _ _ hx
    filter_upwards [hx] with _ h
    intro r hr
    rw [map_smul, h r hr, smul_zero]

end Data

/-- Nilpotent duals detect the germ of matching stable orbital integrals
in the common scalar parameter. -/
def NonstandardGermStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A B : LocalPin v)
    (T : Triple A B) (dg : AmbientHaar A) (dh : AmbientHaar B)
    (D : Data T dg dh) (p : NilParameter A) (q : NilParameter B), CommonParameter T dg dh p q →
    (D.germKernel p q).dualAnnihilator = nilDual (A := B) D.right.classOf ∧
    ((∀ f, ∃ g, Matches T dg dh f g) → ∀ e, D.NilIdentifies e →
      ∀ f g, D.MatchesNear p q f g ↔
        ∀ d : nilDual (A := A) D.left.classOf,
          d.val (D.left.classOf f) = (e d).val (D.right.classOf g))

end Langlands.Stabilization.Descent.Nonstandard.Local
