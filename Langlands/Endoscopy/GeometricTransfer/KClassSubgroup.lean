import Langlands.Endoscopy.GeometricTransfer.KCoverTorus
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTorus

/-! # The finite group indexing regular rational classes on a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.KFrame
open MW SimultaneousTransfer LocalDuality AlgebraicFundamentalGroup

local notation "L" => AlgebraicClosure ℝ
variable {K : KSpace} {p : K.points} (m : RegularModel (K.θ p.1) p.2)

/-- Use the derived group and cover of the component at the base point. -/
def torusChoice (E : m.EnclosingTorus) : Choice ℝ (K.family.component p.1).G :=
  let C := K.family.component p.1
  ⟨E.T, E.t, E.maximal, C.der, C.sc, C.d, C.π, ⟨C.reductive, C.derived, C.cover⟩⟩

/-- Pull back the cover image to the full regular centralizer. -/
def classGroupIn (E : m.EnclosingTorus) : Subgroup (TorusH1 ℝ L m.full) :=
  (torusImage (torusChoice m E)).comap (torusH1Map ℝ L E.j)

theorem mem_classGroupIn (E : m.EnclosingTorus) (x : TorusH1 ℝ L m.full) :
    x ∈ classGroupIn m E ↔ x ∈ classFiber m.toSemisimpleModel := by
  rw [classGroupIn, Subgroup.mem_comap, mem_torusImage]
  change schemeH1Map ℝ L E.t (schemeH1Map ℝ L (CommGroupScheme.groupHom E.j) x) ∈ _ ↔ _
  rw [schemeH1Map_comp, E.fac]
  rfl

theorem classGroupIn_eq (E F : m.EnclosingTorus) : classGroupIn m E = classGroupIn m F := by
  ext x
  rw [mem_classGroupIn, mem_classGroupIn]

variable (hθ : FiniteGeometricOuterOrder (K.θ p.1))

/-- The subgroup of full centralizer cohomology parametrizing rational classes
in the geometric orbit based at `p`, across all real components. -/
def classSubgroup (hθ : FiniteGeometricOuterOrder (K.θ p.1)) : Subgroup (TorusH1 ℝ L m.full) :=
  classGroupIn m (m.exists_enclosingTorus (K.family.component p.1).reductive hθ).some

theorem mem_classSubgroup (x : TorusH1 ℝ L m.full) :
    x ∈ classSubgroup m hθ ↔ x ∈ classFiber m.toSemisimpleModel :=
  mem_classGroupIn m _ x

theorem finite_classSubgroup : Finite (classSubgroup m hθ) := by
  have := regular_h1_finite m
  infer_instance

/-- The class of a corrected conjugator, now with values in the finite group. -/
def subgroupEquiv (hθ : FiniteGeometricOuterOrder (K.θ p.1)) :
    CentralCocycle.Class K p ≃ classSubgroup m hθ :=
  (classEquiv m.toSemisimpleModel).trans
    (Equiv.subtypeEquivRight fun x => (mem_classSubgroup m hθ x).symm)

theorem subgroupEquiv_apply (z : CentralCocycle K p) :
    (subgroupEquiv m hθ z.toClass).val = z.toH1 m.toSemisimpleModel := rfl

/-- Rational orbits identified with a finite abelian group after fixing the base point. -/
def rationalSubgroupEquiv (hθ : FiniteGeometricOuterOrder (K.θ p.1)) :
    Quotient (rationalClasses K p) ≃ classSubgroup m hθ :=
  (orbitEquiv K p).trans (subgroupEquiv m hθ)

/-- Coordinates on any indexing set of distinct and exhaustive rational representatives. -/
def transversalSubgroupEquiv (hθ : FiniteGeometricOuterOrder (K.θ p.1))
    {I : Type*} (a : I → GeometricOrbit K p)
    (unique : ∀ i j, Rational K (a i).val (a j).val → i = j)
    (cover : ∀ q : GeometricOrbit K p, ∃ i, Rational K (a i).val q.val) :
    I ≃ classSubgroup m hθ :=
  (transversalEquiv a unique cover).trans (subgroupEquiv m hθ)

/-- Every complex character on the rational class group extends to full centralizer cohomology. -/
theorem extend_character (χ : classSubgroup m hθ →* ℂˣ) :
    ∃ ψ : TorusH1 ℝ L m.full →* ℂˣ, ∀ x : classSubgroup m hθ, ψ x.val = χ x := by
  have := regular_h1_finite m
  have : NeZero (Monoid.exponent (TorusH1 ℝ L m.full)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective ℂ (classSubgroup m hθ) χ
  exact ⟨ψ, fun x => DFunLike.congr_fun hψ x⟩

end Langlands.Endoscopy.GeometricTransfer.KFrame
