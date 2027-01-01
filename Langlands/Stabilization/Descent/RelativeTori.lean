import Langlands.Stabilization.TwistedElliptic.ClassEdgeIndex
import Langlands.Stabilization.TwistedElliptic.PeriodicityIndex
import Langlands.GroupScheme.Torus.ExistenceProof

/-! # Open subgroups of relative adelic cohomology of two tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent.RelativeTori

open GroupScheme GroupScheme.TorusExistence TwistedElliptic Adelic

universe u

variable {F : Type u} [Field F] {B C : CommGroupScheme (Spec (CommRingCat.of F))}
  (hB : IsTorus B.toGrp) (hC : IsTorus C.toGrp) (g : B.toGrp ⟶ C.toGrp)

private theorem trivial_point {U : Over (Spec (CommRingCat.of F))}
    (x : U ⟶ (trivialTorus F).toGrp.X) : x = 1 :=
  (splitTorus.pointsEquiv PEmpty U).injective (Subsingleton.elim _ _)

/-- Place `B → C` in degrees `-1,0` by adjoining the trivial torus. -/
def pair (hB : IsTorus B.toGrp) (hC : IsTorus C.toGrp) (g : B.toGrp ⟶ C.toGrp) : ThreeTori F where
  A := trivialTorus F
  B := B
  C := C
  torusA := isTorus_trivialTorus F
  torusB := hB
  torusC := hC
  f := trivialTorusHom B.toGrp
  g := g
  complex U x := by
    rw [trivial_point x, ← Category.assoc, MonObj.one_comp, MonObj.one_comp]

variable [NumberField F]

/-- The left coefficient of the adelic-class complex is trivial, as required
by the relative class and obstruction constructions. -/
instance left_subsingleton : Subsingleton (pair hB hC g).classes.A := by
  change Subsingleton (Classes (trivialTorus F))
  have : Subsingleton (Points (trivialTorus F) (GeomAdeles F)) :=
    ⟨fun x y => (trivial_point x).trans (trivial_point y).symm⟩
  unfold Classes
  infer_instance

/-- The edge from `C(𝔸)` has finite cokernel for every map of two tori. -/
theorem edge_finiteIndex : (pair hB hC g).classEdge.range.FiniteIndex := by
  apply ClassEdgeIndex.finiteIndex
  intro L
  let D := pair hB hC g
  have := hB.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsClosedImmersion D.f.hom.hom.left := isClosedSubgroup_trivialTorusHom B.toGrp
  let f : D.A ⟶ D.B := Additive.ofMul D.f
  let U := CommGroupScheme.baseChange (algebraBaseMap F L)
  have : IsFinite (CommGroupScheme.groupHom (U.map f)).hom.hom.left := by
    exact MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F L) D.f).flip
        (inferInstanceAs (IsFinite D.f.hom.hom.left))
  exact cocharacterMapInt_injective_of_isFinite (U.map f)

/-- Openness alone suffices for finite index, without having to choose a
splitting of the logarithmic quotient of the relative class group. -/
theorem finiteIndex_of_open (H : Subgroup (pair hB hC g).classes.H0)
    (ho : IsOpen (H : Set (pair hB hC g).classes.H0)) : H.FiniteIndex := by
  apply ThreeTori.finiteIndex_of_classEdge _ (edge_finiteIndex hB hC g)
  exact (ho.preimage (pair hB hC g).continuous_classEdge).mem_nhds
    (show (pair hB hC g).classEdge 1 ∈ H by rw [map_one]; exact H.one_mem)

/-- A finite, hence compact, set of representatives for an open subgroup. -/
theorem representatives (H : Subgroup (pair hB hC g).classes.H0)
    (ho : IsOpen (H : Set (pair hB hC g).classes.H0)) :
    ∃ R : Set (pair hB hC g).classes.H0, R.Finite ∧ IsCompact R ∧
      ∀ x, ∃ y ∈ R, x / y ∈ H := by
  have := finiteIndex_of_open hB hC g H ho
  obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective H).hasRightInverse
  refine ⟨Set.range s, Set.finite_range _, (Set.finite_range _).isCompact, fun x =>
    ⟨s (QuotientGroup.mk' H x), Set.mem_range_self _, ?_⟩⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' H _ = 1
  rw [map_div, hs, div_self']

end Langlands.Stabilization.Descent.RelativeTori
