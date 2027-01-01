import Langlands.Stabilization.Descent.DescentComparison

/-! # Multiplicity of the distinguished datum in the refined sum -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement

universe u v w r

namespace DescentMaximalFibre

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} (K : E.Torus) (p : Pair E.C) (D₀ : (E.S.input E.i).X.Datum)

/-- The endoscopic summands in the chosen equivalence class. -/
def Over (z : K.Triple p) : Prop :=
  ∃ j, K.q z.1 = .inl j ∧ (E.family.datum j).Equivalent D₀

/-- Multiplicities before projecting to the descended datum. -/
structure Count (z : K.Triple p) : Prop where
  torus : {t | K.q t = K.q z.1} = {z.1}
  outer : Subsingleton (E.outer (K.q z.1))
  lifts : K.admissible p z.1 = {z.2.val}
  omega : ∀ σ, z.2.val.omega σ = 1
  fix : (E.H (E.child (K.q z.1)).val).fix z.2.val = {1}
  weyl : Nat.card ((E.B (K.q z.1)).central z.2.val.mu) = Nat.card E.C.W
  numerator : weight (E.H (E.child (K.q z.1)).val) z.2.val = (Nat.card E.C.W : ℂ)
  unique : ∀ y : K.Triple p, Over K p D₀ y ↔ y = z

/-- In each local profile, follow the same triple through the comparison bijection. -/
def Projected (z : K.Triple p) (C : DescentComparison.Data.{u,v,w,r} K p) : Prop :=
  (∀ h (y : K.J p C.Y C.π h), Over K p D₀ y.val → h = C.π z) ∧
  ∀ h₀ (hπ : C.π z = h₀) (x : C.Y.Profiles h₀) (i : (C.Y.row h₀ x).J),
    Over K p D₀ ((C.rows h₀ x).symm i).val ↔ i = C.rows h₀ x ⟨z, hπ⟩

end DescentMaximalFibre

open DescentMaximalFibre

/-- The torus orbit, the normalized lift and the profile indices of VII.9.7. -/
def DescentMaximalFibreStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} (K : E.Torus) (p : Pair E.C)
    (D₀ : (E.S.input E.i).X.Datum) (z : K.Triple p),
    Over K p D₀ z →
    (E.B (K.q z.1)).central z.2.val.mu = ⊤ →
    Nonempty ((E.B (K.q z.1)).W ≃ E.C.W) →
    (∀ x, (K.raw z.1 x).mu = p.mu → x.mu = z.2.val.mu) →
    Count K p D₀ z ∧ ∀ C : DescentComparison.Data.{u,v,w,r} K p, Projected K p D₀ z C

end Langlands.Stabilization.Descent
