import Langlands.Stabilization.Descent.ParticularLiftComparison

/-! # Localizing the maximal norm at the given family index -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentRefinement ParticularLift

universe u

/-- Agreement on geometric torus points, allowing one local Weyl conjugation
for the choice of the two local identifications. -/
def ParticularNorm.Agrees {F k : Type} [Field F] [NumberField F] [Field k]
    {X Y : Triplet F} {C B : Coordinates F} {A : Framed X C} {D : Framed Y B}
    {f : Change B C} (h : Aligned A D f) {Bv Cv : Coordinates k}
    (l : Change B Bv) (r : Change C Cv) (g : Change Bv Cv) (v : Cv.W) : Prop :=
  l.restrict = r.restrict ∧ Function.Injective r.torus ∧
    ∀ x : A.frame.T.Target,
      g.torus (l.torus (D.write (D.frame.T.conorm (h.c.w x * h.z.val)))) =
        Cv.act v (r.torus (A.write x))

/-- Agreement on torus points determines the local Weyl embedding and shift,
and gives the commuting square on classes in the selected expansion. -/
def ParticularNormLocalizationStatement : Prop :=
  (∀ {F k : Type} [Field F] [NumberField F] [Field k]
    {X Y : Triplet F} {C B : Coordinates F} {A : Framed X C} {D : Framed Y B}
    {f : Change B C} (h : Aligned A D f) {Bv Cv : Coordinates k}
    (l : Change B Bv) (r : Change C Cv) (g : Change Bv Cv) (v : Cv.W),
    f.IsEndoscopic → l.IsRestriction → r.IsRestriction → g.IsEndoscopic →
    ParticularNorm.Agrees h l r g v →
    (∀ w, g.weyl (l.weyl w) = v * r.weyl (f.weyl w) * v⁻¹) ∧
    (∀ σ, g.shift σ = v * r.weyl (f.shift (r.restrict σ)) * Cv.gal σ v⁻¹) ∧
    (∀ p, let a := r.onPair (f.onPair p)
          let b := g.onPair (l.onPair p)
          b.mu = Cv.act v a.mu ∧ ∀ σ, b.omega σ = v * a.omega σ * Cv.gal σ v⁻¹) ∧
    ∀ y, r.onStab (f.onStab y) = g.onStab (l.onStab y)) ∧
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (j : E.family.J)
    (A : Framed (E.S.input E.i).X E.C)
    (D : Framed (E.S.input (E.child (.inl j)).val).X (E.B (.inl j)))
    (h : Aligned A D (E.P.norm E.i j)),
    (∀ v : V, ∃ w, ParticularNorm.Agrees h
      ((E.P.data (E.child (.inl j)).val).restriction v) ((E.P.data E.i).restriction v)
      (E.P.localNorm E.i j v) w) →
    ∀ y, (E.P.data E.i).loc ((E.P.norm E.i j).onStab y) =
      E.P.normV E.i j ((E.P.data (E.child (.inl j)).val).loc y)

end Langlands.Stabilization.Descent
