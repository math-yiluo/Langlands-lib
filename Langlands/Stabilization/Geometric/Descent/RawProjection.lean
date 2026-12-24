import Langlands.Stabilization.Geometric.Descent.RationalNormalization
import Langlands.Stabilization.Geometric.Descent.InvariantSum

/-! # Coefficients before central projection and choice of representatives -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G}

/-- The raw scalar for the chosen rational representative and orbital measure.
Only its values over the given admissible label will enter the projection. -/
abbrev RawInvariant {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    (χ : Z.Character) (S : Finset (Place F)) :=
  ∀ p : RationalOrbit χ S, OrbitalLift.QuotientMeasure p.heightPoint → ℂ

namespace RawInvariant

variable (a : RawInvariant χ S)

def Realized (y : InvariantRow A) : Prop := y.raw = a y.rep y.measure

/-- The part of (2.4) needed on a fibre where the projected weight vanishes. -/
def Support (K : ∀ i, Levels (G.component i).G) (y : InvariantRow A) : Prop :=
  ∃ b : ℂ, a y.rep y.measure = invariantWeight (G.component y.rep.i).reductive S
    (K y.rep.i) y.rep.s * (Nat.card (y.rep.pair.stabilizer S) : ℂ)⁻¹ * b

/-- Input at one admissible label. The central projection is required for
any choice of representatives with the corresponding raw coefficients. -/
structure Projection (C : CoefficientFamilies.{u,v,w,r} A) (e : A.Γ)
    (K : ∀ i, Levels (G.component i).G) : Prop where
  finite : ∃ Y : InvariantExpansion A e K, ∀ j, a.Realized (Y.row j)
  support : ∀ y : InvariantRow A, y.label = e → y.rep.pair.Meets S (K y.rep.i) → a.Support K y
  projects : ∀ Y : InvariantExpansion A e K, (∀ j, a.Realized (Y.row j)) → Y.Projects C

end RawInvariant

namespace InvariantExpansion

variable (Y : InvariantExpansion A e K)

/-- Change the representatives, keeping the original finite index set. -/
def changeRows (hc : RationalComponentRatioStatement.{u}) (f : Y.I → InvariantRow A)
    (h : ∀ j, SameRationalClass q S K (Y.row j).key (f j).key)
    (hm : ∀ j, (f j).rep.pair.Meets S (K (f j).rep.i)) : InvariantExpansion A e K where
  I := Y.I
  row := f
  label j := (h j).label_eq.symm.trans (Y.label j)
  meets := hm
  unique j m hjm := Y.unique j m (((h j).trans hjm hc).trans ((h m).symm hc) hc)
  covers p hp hmp := by
    obtain ⟨j, hj⟩ := Y.covers p hp hmp
    exact ⟨j, ((h j).symm hc).trans hj hc⟩

theorem changeRows_index (hc : RationalComponentRatioStatement.{u}) (f : Y.I → InvariantRow A)
    (h : ∀ j, SameRationalClass q S K (Y.row j).key (f j).key)
    (hm : ∀ j, (f j).rep.pair.Meets S (K (f j).rep.i)) (j : Y.I) :
    (Y.changeRows hc f h hm).index j = Y.index j := Subtype.ext (h j).project_eq.symm

end InvariantExpansion

namespace InvariantTerm.Rows

variable {X : InvariantTerm.{u,v,w,r} A e} (W : X.Rows K)

/-- Coverage among pairs with the prescribed semisimple part, before any
selection by the ambient label or by central units. -/
def Complete : Prop := ∀ p : RationalPair G X.i X.s, p.Meets S (K X.i) →
  ∃ b, p.ConjugateBy S 1 (W.pair b)

theorem representative (hc : RationalComponentRatioStatement.{u})
    (hK : HyperspecialOutside S (K X.i)) (hb : BoundedOutside S X.s) (hw : W.Complete)
    (y : InvariantRow A) (hy : y.label = e) (hm : y.rep.pair.Meets S (K y.rep.i))
    (he : y.fibre hy = X.fibre) : ∃ b, SameRationalClass q S K y.key (W.row b).key ∧
      (W.row b).rep.pair.Meets S (K (W.row b).rep.i) := by
  obtain ⟨p, hp, h⟩ := y.normalize X hK hb hm hy he
  obtain ⟨b, hg⟩ := hw p hp
  refine ⟨b, h.trans ?_ hc, ?_⟩
  · rw [(W.raw b).fixed]
    exact sameRationalClass_iff.mpr ⟨1, Subgroup.one_mem _, 1, by simp, hg⟩
  · change (W.row b).key.2.2.Meets S (K (W.row b).key.1)
    rw [(W.raw b).fixed]
    exact W.pair_meets hc y.rep.arch hK hb b

end InvariantTerm.Rows

end Langlands.Stabilization.Geometric.Descent
