import Langlands.Stabilization.Descent.ParameterPlaces

/-! # Torus and inertia tests under endoscopic change of parameters -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableParameters StableCorrespondence Input.Parameters

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {v : FinitePlace F} {C B : Coordinates (Geometric.AtPlace F (.inr v))}

/-- The orbit of the integral torus on the class of an origin, in coordinates
of VII.1.5. The characters are those used to test integrality on the torus. -/
def integralOrbit (v : FinitePlace F) (C : Coordinates (Geometric.AtPlace F (.inr v)))
    (X : Set (C.T →* (LocalBar v)ˣ)) (e : C.E) : Set C.Mu :=
  {m | ∃ t, (∀ χ ∈ X, LocalUnit v (χ t).val) ∧ C.present t e = m}

/-- VII.1.5 (6) and triviality of inertia on the ambient Weyl group. -/
structure LevelChart (v : FinitePlace F) (C : Coordinates (Geometric.AtPlace F (.inr v))) where
  characters : Set (C.T →* (LocalBar v)ˣ)
  origin : C.E
  invariant : ∀ w m, C.act w m ∈ integralOrbit v C characters origin ↔
    m ∈ integralOrbit v C characters origin
  unramified : ∀ σ ∈ Endoscopy.Global.inertia v, C.gal σ = 1

namespace LevelChart

variable (L : LevelChart v C)

def orbit := integralOrbit v C L.characters L.origin

/-- (nr3) on a class of pairs. -/
def Integral (x : Stab C) : Prop := ∃ p : Pair C, p.classOf = x ∧ p.mu ∈ L.orbit

/-- (nr4) before choosing the positive representative. -/
def Inertial (v : FinitePlace F) {C : Coordinates (Geometric.AtPlace F (.inr v))}
    (x : Stab C) : Prop :=
  ∃ p : Pair C, p.classOf = x ∧ ∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ ∈ C.central p.mu

/-- Compatibility of the torus orbits under the inverse isomorphism of
VII.1.7, and the unramified endoscopic shift. -/
def Compatible (M : LevelChart v B) (f : Change C B) : Prop :=
  f.IsEndoscopic ∧ f.torus '' L.orbit = M.orbit ∧
    ∀ σ ∈ Endoscopy.Global.inertia v, f.shift σ = 1

end LevelChart

namespace Input.Parameters.Outside

variable {A : Input F V} {P : A.Parameters} (R : P.Outside)

abbrev Charts := ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → LevelChart v (R.target v)

/-- The intersection criterion of VII.1.6 (i)–(ii) under the root tests. -/
def Criterion (L : R.Charts) : Prop :=
  ∀ x, R.Good x → (R.GoodLevel x ↔
    ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
      (L v h).Integral ((R.restriction v).onStab x) ∧
      LevelChart.Inertial v ((R.restriction v).onStab x))

end Input.Parameters.Outside

namespace System.Parameters

variable {S : System.{u} F V} (P : S.Parameters) (R : P.Places)

/-- Localizations of the endoscopic changes at the omitted places. -/
structure OutsideChanges where
  charts : ∀ i, (R i).Charts
  criterion : ∀ i, (R i).Criterion (charts i)
  norm : ∀ i (j : (S.family i).J) (v : FinitePlace F), (Sum.inr v : Place F) ∉ V →
    Change ((R (S.child i j).val).target v) ((R i).target v)
  compatible : ∀ i j v h, (charts (S.child i j).val v h).Compatible (charts i v h) (norm i j v h)
  localize : ∀ i j v h y, ((R i).restriction v).onStab ((P.norm i j).onStab y) =
    (norm i j v h).onStab (((R (S.child i j).val).restriction v).onStab y)

/-- The level part of VII.1.7 (3)–(4) and its global consequence in VII.3.7. -/
def LevelComparisonStatement : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (v : FinitePlace F)
    (C : Coordinates (Geometric.AtPlace F (.inr v))) (L : LevelChart v C),
    (∀ p : Pair C, (L.Integral p.classOf ↔ p.mu ∈ L.orbit) ∧
      (LevelChart.Inertial v p.classOf ↔
        ∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ ∈ C.central p.mu) ∧
      (∀ H : Subgroup C.W, Disjoint H (C.central p.mu) →
        (∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ ∈ H) →
        (LevelChart.Inertial v p.classOf ↔ ∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ = 1))) ∧
    (∀ (B : Coordinates (Geometric.AtPlace F (.inr v))) (M : LevelChart v B)
      (f : Change C B), L.Compatible M f →
      ∀ x, (L.Integral x ↔ M.Integral (f.onStab x)) ∧
      (LevelChart.Inertial v x → LevelChart.Inertial v (f.onStab x)))) ∧
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (S : System.{u} F V)
    (P : S.Parameters) (R : P.Places), P.OutsideChanges R →
    ∀ i j y, (R i).Good ((P.norm i j).onStab y) → (R (S.child i j).val).GoodLevel y →
      (R i).GoodLevel ((P.norm i j).onStab y)

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
