import Langlands.Stabilization.Elliptic.SL2.Determinant
import Langlands.Stabilization.Elliptic.KottwitzGroup
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Reductive.QuasiSplit
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne

/-! # The elliptic torus of SL₂ as regular elliptic centralizer -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

/-- One torus and the rational sections for all of its elements. The centralizer
condition is equality on tests over the base, including nonreduced tests. -/
structure TorusModel (d : F) [Fact (¬ IsSquare d)] where
  inclusion : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)).toGrp ⟶ group F
  maximal : IsMaximalTorus inclusion
  cover : IsSimplyConnectedDerivedCover (𝟙 (group F)) (𝟙 (group F))
  point : Torus d → SectionPoints F (group F)
  matrix : ∀ (z : Torus d) (A : Type) [CommRing A] [Algebra F A],
    coordinates F A (extendSection F (group F) A (point z)) =
      Matrix.SpecialLinearGroup.map (algebraMap F A) (embed d z)
  centralizer : ∀ (z : Torus d), z.val.val.im ≠ 0 →
    ((group F).pointCentralizer (point z)).IsRepresentedBy inclusion

/-- The choices for the algebraic fundamental group with both cover maps identities. -/
def TorusModel.choice {d : F} [Fact (¬ IsSquare d)] (m : TorusModel d) : Choice F (group F) where
  torus := WeilGm.normOneCommGroupScheme (CommRingCat.of F) (Extension d)
  inclusion := m.inclusion
  isMaximal := m.maximal
  derived := group F
  cover := group F
  derivedInclusion := 𝟙 _
  covering := 𝟙 _
  isCover := m.cover

/-- The split group supplies the quasi-split form and its own derived cover.
Every nonsquare gives such a model, and the projection from the actual
preimage torus is an isomorphism. -/
def RealizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    IsQuasiSplit (group F) ∧ IsSimplyConnected (group F) ∧
    ∀ (d : F) [Fact (¬ IsSquare d)],
      Nonempty (TorusModel d) ∧ ∀ m : TorusModel d, IsIso m.choice.scToTorus

end Langlands.Stabilization.Elliptic.SL2
