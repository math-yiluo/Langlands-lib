import Langlands.Endoscopy.Weighted.FacetReduction

/-! # A common finite action and its compact realizations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v : ToralPoint D ℚ}

/-- One finite group acting additively at every depth of the position. -/
structure Residual (t : Transport R k) (v : ToralPoint D ℚ) where
  H : Type r
  [group : Group H]
  [finite : Finite H]
  [action : ∀ d : ℚ, DistribMulAction H (t.grade v d)]

attribute [instance] Residual.group Residual.finite Residual.action

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {f : C.Coordinates} {M : Residual t v}

local instance rationalTopology (C : Chart R P) : TopologicalSpace (rationalPoints C.G) :=
  rationalPointTopology F C.G.X

/-- Compact open reduction in the rational group, with the same group map
at all depths. The grade maps are the actual coordinate reductions. -/
structure Compact (f : C.Coordinates) (M : Residual t v) where
  K : Subgroup (rationalPoints C.G)
  isOpen : IsOpen (K : Set (rationalPoints C.G))
  isCompact : IsCompact (K : Set (rationalPoints C.G))
  red : K →* M.H
  onto : Function.Surjective red
  kerOpen : IsOpen (red.ker.map K.subtype : Set (rationalPoints C.G))
  range_eq (d : ℚ) : (f.leading v d).range = t.grade v d
  stable (d : ℚ) (g : K) (X : f.lattice v d) : g.val • X.val ∈ f.lattice v d
  equivariant (d : ℚ) (g : K) (X : f.lattice v d) :
    f.reduce v d t (range_eq d).le ⟨g.val • X.val, stable d g X⟩ =
      red g • f.reduce v d t (range_eq d).le X

namespace Compact

variable (U : Compact f M)

/-- The kernel viewed inside the whole rational group. -/
def positive : Subgroup (rationalPoints C.G) := U.red.ker.map U.K.subtype

theorem positive_le : U.positive ≤ U.K := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

theorem strict_stable (d : ℚ) (g : U.K) {X : RationalLie.Space C.G}
    (hX : X ∈ f.strict v d) : g.val • X ∈ f.strict v d := by
  let Y : f.lattice v d := ⟨X, f.strict_le v d hX⟩
  have hY := (f.reduce_zero_iff v d t (U.range_eq d).le Y).mpr hX
  apply (f.reduce_zero_iff v d t (U.range_eq d).le ⟨_, U.stable d g Y⟩).mp
  rw [U.equivariant, hY, smul_zero]

end Compact
end Langlands.Endoscopy.Weighted.Facet
