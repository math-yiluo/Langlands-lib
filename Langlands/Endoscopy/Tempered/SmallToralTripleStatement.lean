import Langlands.Endoscopy.Generic.DiagramParameters

/-! # Small representatives in a fixed torus diagram -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace LieKernel Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

/-- On a fixed diagram, even if the conjugating element varies with `y`,
the `H` and `G` representatives and the common torus coordinate of a
regular triple are all small when `y` is small. -/
def SmallToralTripleStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    {C : OrdinaryContext K G S H}, IsConnectedReductive H →
    ∀ {v w} (d : C.Diagram v w),
      letI : IsAffineHom d.target.Z.T.toGrp.X.hom := d.target.Z.maximal.2.1.isAffineHom
      ∀ U ∈ 𝓝 (0 : Space G), ∀ V ∈ 𝓝 (0 : Space H),
      ∀ P : Space d.target.Z.T.toGrp → Prop, (∀ᶠ t in 𝓝 0, P t) →
      ∀ᶠ y in 𝓝 (0 : Space H), ∀ (h : rationalPoints H) (x : Space G) (z : Space S)
        (a : Generic.ToralTriple d (h • y) x z),
        x ∈ U ∧ h • y ∈ V ∧ P (Additive.ofMul a.s)

end Langlands.Endoscopy.Tempered
