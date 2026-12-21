import Langlands.Stabilization.Elliptic.RegularTransfer
import Langlands.Stabilization.Elliptic.AdelicRegrouping
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.GroupScheme.LocalGroupIso

/-! # Compact sets and adelic orbits in the strongly regular elliptic locus -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open GroupScheme Global TraceFormula BaseChange MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}

/-- An inner twisting from a reference group to the group of integration. -/
structure InnerIdentification {F : Type} [Field F]
    (J G : GroupScheme (Spec (CommRingCat.of F))) where
  ψ : LocalGroupIso J G ((algSpec (CommRingCat.of F)).obj
    (op (CommAlgCat.of F (AlgebraicClosure F))))
  inner : ∀ σ : Gal(AlgebraicClosure F/F), ∃ u : Lie.AffinePoints G (AlgebraicClosure F),
    ∀ x : Lie.AffinePoints J (AlgebraicClosure F),
      Lie.affineMap G σ.toAlgHom (ψ.toFun (𝟙 _) x) =
        u * ψ.toFun (𝟙 _) (Lie.affineMap J σ.toAlgHom x) * u⁻¹

namespace InnerIdentification

/-- Use the group itself as reference group. -/
def refl (G : GroupScheme (Spec (CommRingCat.of F))) : InnerIdentification G G where
  ψ := { toFun := fun _ => MulEquiv.refl _, naturality := fun _ _ _ => rfl }
  inner := by
    intro σ
    exact ⟨1, fun x => by simp⟩

variable (e : InnerIdentification J G) (z : StrongClass F J)

/-- The geometric image of the representative. -/
def point : Lie.AffinePoints G (AlgebraicClosure F) :=
  e.ψ.toFun (𝟙 _) (extendSection F J (AlgebraicClosure F) z.rep.element)

/-- Geometric class in the target of the twisting. -/
def image : GeometricClass F G := ConjClasses.mk (e.point z)

/-- A stable class and an adelic orbit over it. -/
abbrev Orbits := Σ z : StrongClass F J, AdelicClasses F G (e.image z)

/-- Stable conjugacy to the given section at every completion, tested in a
common algebraically closed overfield. -/
def LocallyFrom (x : AdelicGroupPoints F G) : Prop :=
  ∀ (v : Place F) (K : Type) [Field K] [IsAlgClosed K] [Algebra F K]
    (j : placeCompletion F v →ₐ[F] K) (i : AlgebraicClosure F →ₐ[F] K),
    IsConj (Lie.affineMap G (j.comp (adeleProjection F v)) x) (Lie.affineMap G i (e.point z))

end InnerIdentification

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The global class criterion, finiteness on compact sets, properness of
the individual orbit maps and integrability of compactly supported tests. -/
def RegularOrbitFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G →
    (∀ (z : StrongClass F J) (x : AdelicGroupPoints F G),
      x ∈ adelicLocus F G (e.image z) ↔ e.LocallyFrom z x) ∧
    (∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      {a : e.Orbits | ∃ x ∈ C, ConjClasses.mk x = a.2.val}.Finite ∧
      ∀ (z : StrongClass F J) (y : adelicLocus F G (e.image z)),
        IsCompact ((twistedOrbitFunction (MonoidHom.id _) y.val id) ⁻¹' C)) ∧
    ∀ (z : StrongClass F J) (dg : Measure (AdelicGroupPoints F G)), dg.IsHaarMeasure →
      ∀ (m : RegularOrbitalMeasures (MonoidHom.id _) dg (adelicLocus F G (e.image z)))
        (f : AdelicGroupPoints F G → ℂ), Continuous f → HasCompactSupport f →
        ∀ y : adelicLocus F G (e.image z),
          Integrable (twistedOrbitFunction (MonoidHom.id _) y.val f) (m.quotient y)

end Langlands.Stabilization.Elliptic
