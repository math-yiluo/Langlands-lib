import Langlands.Endoscopy.SimultaneousTransfer.GeometricClass
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion
import Langlands.Endoscopy.SimultaneousTransfer.SchemeCentralizer
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup

/-! # Properness of semisimple twisted orbits from the geometric inputs

Closedness of the geometric twisted class (`GeometricClassClosedStatement`) and relative
openness of rational twisted classes (`RationalClassOpenStatement`) together imply that the
rational twisted class of a semisimple point is closed in `G(F)`. With the finiteness of the
rational component group of the centralizer, the properness criterion
`TwistedSpace.isProperMap_cosetOrbit_of_isClosed` then gives
`SemisimpleOrbitProperStatement`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped PointInstances

universe u

section Class

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

theorem mem_geometricClass {θ : G ≅ G} {p y : rationalPoints G} :
    y ∈ geometricClass θ p ↔ ∃ g,
      GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G y =
        (rationalTwist ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)).conj g
          (GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G p) :=
  Iff.rfl

theorem geometricClass_subset_of_mem {θ : G ≅ G} {p z : rationalPoints G}
    (hz : z ∈ geometricClass θ p) : geometricClass θ z ⊆ geometricClass θ p := by
  obtain ⟨g, hg⟩ := mem_geometricClass.1 hz
  intro y hy
  obtain ⟨g', hg'⟩ := mem_geometricClass.1 hy
  refine mem_geometricClass.2 ⟨g * g', ?_⟩
  rw [hg', hg, Langlands.Endoscopy.TwistedSpace.conj_mul]

theorem mem_geometricClass_symm {θ : G ≅ G} {p z : rationalPoints G}
    (hz : z ∈ geometricClass θ p) : p ∈ geometricClass θ z := by
  obtain ⟨g, hg⟩ := mem_geometricClass.1 hz
  refine mem_geometricClass.2 ⟨g⁻¹, ?_⟩
  rw [hg, TwistedSpace.conj_inv_conj]

/-- The geometric class of any of its members is the same class. -/
theorem geometricClass_eq_of_mem {θ : G ≅ G} {p z : rationalPoints G}
    (hz : z ∈ geometricClass θ p) : geometricClass θ z = geometricClass θ p :=
  (geometricClass_subset_of_mem hz).antisymm
    (geometricClass_subset_of_mem (mem_geometricClass_symm hz))

end Class

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The rational twisted space `G(F)θ` is topological. -/
theorem rationalTwist_isTopological (θ : G ≅ G) : (rationalTwist θ).IsTopological :=
  Langlands.Endoscopy.TwistedSpace.ofAut_isTopological
    { toMulEquiv := rationalPoints.mapEquiv θ
      continuous_toFun := continuous_rationalPointMap F θ.hom.hom.hom
      continuous_invFun := continuous_rationalPointMap F θ.inv.hom.hom }

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- If the geometric class of `p` is closed and every rational twisted class is cut out from
its geometric class by an open set, then the rational twisted class of `p` is closed: it is
the geometric class minus the open rational classes it does not meet. -/
theorem isClosed_range_conj_of_geometricClass (θ : G ≅ G) (p : rationalPoints G)
    (hclosed : IsClosed (geometricClass θ p))
    (hopen : ∀ z : rationalPoints G, ∃ U : Set (rationalPoints G), IsOpen U ∧
      U ∩ geometricClass θ z = Set.range fun x => (rationalTwist θ).conj x z) :
    IsClosed (Set.range fun x => (rationalTwist θ).conj x p) := by
  choose U hU hUeq using hopen
  have hR : ∀ z y : rationalPoints G, y ∈ Set.range (fun x => (rationalTwist θ).conj x z) ↔
      y ∈ U z ∧ y ∈ geometricClass θ z := by
    intro z y
    rw [← hUeq z]
    rfl
  have key : Set.range (fun x => (rationalTwist θ).conj x p) = geometricClass θ p ∩
      (⋃ z ∈ geometricClass θ p \ Set.range (fun x => (rationalTwist θ).conj x p), U z)ᶜ := by
    ext y
    constructor
    · intro hy
      have hy' := (hR p y).1 hy
      refine ⟨hy'.2, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      rintro z ⟨hzO, hzR⟩ hyU
      apply hzR
      have hyz : y ∈ Set.range fun x => (rationalTwist θ).conj x z :=
        (hR z y).2 ⟨hyU, by rw [geometricClass_eq_of_mem hzO]; exact hy'.2⟩
      obtain ⟨a, rfl⟩ := hyz
      obtain ⟨b, hb⟩ := hy
      refine ⟨b * a⁻¹, ?_⟩
      change (rationalTwist θ).conj (b * a⁻¹) p = z
      rw [Langlands.Endoscopy.TwistedSpace.conj_mul,
        show (rationalTwist θ).conj b p = (rationalTwist θ).conj a z from hb,
        TwistedSpace.conj_inv_conj]
    · rintro ⟨hyO, hyU⟩
      by_contra hyR
      apply hyU
      simp only [Set.mem_iUnion]
      exact ⟨y, ⟨hyO, hyR⟩, ((hR y y).1 ⟨1, TwistedSpace.conj_one _ y⟩).1⟩
  rw [key]
  exact hclosed.inter (isOpen_biUnion fun z _ => hU z).isClosed_compl

end Topology

/-- Mœglin–Waldspurger I.4.11(i) from the two geometric inputs: closedness of geometric
twisted classes of semisimple points and relative openness of rational twisted classes. -/
theorem semisimpleOrbitProper_of_geometricClass
    (closed : GeometricClassClosedStatement.{u}) (rational : RationalClassOpenStatement.{u}) :
    SemisimpleOrbitProperStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ hG θ hθ p m h
  obtain ⟨-, -, ⟨e⟩⟩ := schemeCentralizer G θ p m.Z m.i m.represents
  exact TwistedSpace.isProperMap_cosetOrbit_of_isClosed (rationalTwist θ)
    (rationalTwist_isTopological θ) p h (Finite.of_equiv _ e.symm)
    (isClosed_range_conj_of_geometricClass θ p (closed G hG θ hθ p m.semisimple)
      (fun z => rational G hG θ z))

end Langlands.Endoscopy.SimultaneousTransfer
