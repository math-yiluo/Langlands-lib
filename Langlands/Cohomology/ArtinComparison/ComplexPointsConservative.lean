import Langlands.AlgebraicGeometry.PointTopology.RationalPoints
import Langlands.Cohomology.ArtinComparison.InverseImageExact
import Langlands.Geometry.EtaleDerivedSections
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # Complex points detect isomorphisms of étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom]

/-- The complex geometric points as a family of points of the small étale site. -/
abbrev complexEtalePoints : ObjectProperty X.left.smallEtaleTopology.Point :=
  ObjectProperty.ofObj (complexEtalePoint X)

/-- A sieve on a Jacobson étale object is covering if its arrows cover the closed points. -/
theorem covering_of_covers_closedPoints {Y : Scheme} {U : Y.Etale} [JacobsonSpace U.left]
    (S : Sieve U) (h : ∀ x : U.left, IsClosed ({x} : Set U.left) →
      ∃ (V : Y.Etale) (f : V ⟶ U) (v : V.left), S f ∧ f.left v = x) :
    S ∈ Y.smallEtaleTopology U := by
  obtain ⟨ι, V, f, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  let W : Set U.left := ⋃ i, Set.range (f i).left
  have hW : IsOpen W := isOpen_iUnion (fun i => (f i).left.isOpenMap.isOpen_range)
  change W = Set.univ
  by_contra heq
  have hn : Wᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa using heq)
  obtain ⟨x, hx, hc⟩ := nonempty_inter_closedPoints hn hW.isClosed_compl.isLocallyClosed
  obtain ⟨Z, g, z, ⟨_, a, _, ⟨i⟩, rfl⟩, hgz⟩ := h x hc
  exact hx (Set.mem_iUnion.mpr ⟨i, a.left z, hgz⟩)

/-- Closed-point detection of covers makes the complex geometric points conservative. -/
theorem isConservative_complexEtalePoints : (complexEtalePoints X).IsConservativeFamilyOfPoints :=
  .mk' (fun {U} S hS => by
    let U' := (complexEtaleOver X).obj U
    have : LocallyOfFiniteType U'.left.hom :=
      inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))
    have : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U'.left.hom
    apply covering_of_covers_closedPoints S
    intro x hx
    let p : Spec (.of ℂ) ⟶ U.left := pointOfClosedPoint U'.left.hom x hx
    let t : RationalPoint ℂ U'.left := Over.homMk p (pointOfClosedPoint_comp U'.left.hom x hx)
    let tX : RationalPoint ℂ X := t ≫ U'.hom
    let xC : complexPoints X := rationalPointEquiv ℂ X tX
    have hxC : xC.left = p ≫ U.hom := rationalPointEquiv_left ℂ X tX
    let Φ : (complexEtalePoints X).FullSubcategory := ⟨complexEtalePoint X xC, ⟨xC⟩⟩
    let z : Φ.obj.fiber.obj U := Over.homMk p hxC.symm
    obtain ⟨V, f, hf, y, hy⟩ := hS Φ z
    have hy' : y.left ≫ f.left = p :=
      congrArg (fun w : Φ.obj.fiber.obj U => w.left) hy
    let c : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
    refine ⟨V, f, y.left c, hf, ?_⟩
    exact (congrArg (fun (g : Spec (.of ℂ) ⟶ U.left) => g c) hy').trans
      (pointOfClosedPoint_apply U'.left.hom x hx c))

variable (R : Type) [CommRing R]

/-- An étale module sheaf with zero stalk at each complex geometric point is zero. -/
theorem isZero_of_complexEtaleStalks (F : Langlands.Geometry.EtaleDerivedSections.ModuleSheaf X.left R)
    (h : ∀ x : complexPoints X, IsZero ((complexEtalePoint X x).sheafFiber.obj F)) : IsZero F := by
  have : PreservesLimitsOfSize.{0, 1} (forget (ModuleCat.{0} R)) :=
    (ModuleCat.adj R).rightAdjoint_preservesLimits
  have : X.left.smallEtaleTopology.HasSheafCompose (forget (ModuleCat.{0} R)) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  rw [IsZero.iff_id_eq_zero]
  apply ((isConservative_complexEtalePoints X).jointlyFaithful (ModuleCat.{0} R)).map_injective
  rintro ⟨_, ⟨x⟩⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (h x).eq_of_src _ _

end Langlands.Cohomology.ArtinComparison
