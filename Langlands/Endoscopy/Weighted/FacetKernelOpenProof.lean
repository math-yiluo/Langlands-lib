import Langlands.Endoscopy.Weighted.FacetModelImage
import Langlands.Endoscopy.Weighted.FacetFixerTopologyProof

/-! # Openness of the kernel of the leading-term action of a full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj TensorProduct RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : NontriviallyNormedField K := spectralNorm.nontriviallyNormedField F K
private local instance : NormedAlgebra F K := spectralNorm.normedAlgebra F K

attribute [local instance] fixerTopology

local instance kernelRootsFintype : Fintype R := Fintype.ofFinite R

namespace FixerTopology

/-- The rational adjoint action of a point is additive. -/
theorem smul_sub (C : Chart R P) (g : rationalPoints C.G) (X Y : RationalLie.Space C.G) :
    g • (X - Y) = g • X - g • Y :=
  map_sub (adjoint C.G F (AffineWeil.sectionsCoeffEquiv F C.G g)) X Y

/-- Extension of scalars to the separable closure is additive. -/
theorem extend_sub (C : Chart R P) (X Y : RationalLie.Space C.G) :
    (GeometricLie.extend K C.G (X - Y)).val =
      (GeometricLie.extend K C.G X).val - (GeometricLie.extend K C.G Y).val :=
  map_sub (lieKernelMapLinear C.G (Algebra.ofId F K)) X Y

/-- Near the identity, the rational adjoint action moves each coordinate
lattice into the lattice of depth one higher. -/
theorem exists_nhds_sub_mem_lattice (C : Chart R P) (v : ToralPoint D ℚ) (f : C.Coordinates) :
    ∃ U : Set (rationalPoints C.G), IsOpen U ∧ (1 : rationalPoints C.G) ∈ U ∧
      ∀ g ∈ U, ∀ d, ∀ X ∈ f.lattice v d, g • X - X ∈ f.lattice v (d + 1) := by
  obtain ⟨U, hU, h1U, hdiff⟩ := exists_nhds_diff C v (scale_pos (F := F) 1)
  refine ⟨U, hU, h1U, fun g hg d X hX => ?_⟩
  rw [← f.splitBound_iff] at hX ⊢
  rw [extend_sub, Chart.extend_smul]
  rw [splitBound_iff] at hX ⊢
  intro j
  have h := hdiff g hg _ (scale_nonneg d) _ hX j
  rw [map_sub, Pi.sub_apply, scale_add, mul_comm (scale F d) (scale F 1), mul_assoc]
  exact h

/-- The elements of the full fixer moving each coordinate lattice into the
corresponding strict lattice. -/
def kernel (C : Chart R P) (v : ToralPoint D ℚ) (f : C.Coordinates) :
    Subgroup (rationalPoints C.G) where
  carrier := {g | g ∈ C.fixer v ∧ ∀ d, ∀ X ∈ f.lattice v d, g • X - X ∈ f.strict v d}
  one_mem' := ⟨(C.fixer v).one_mem, fun d X _ => by
    rw [one_smul, sub_self]
    exact (f.strict v d).zero_mem⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨(C.fixer v).mul_mem hg hh, fun d X hX => ?_⟩
    have e : (g * h) • X - X = (g • (h • X) - h • X) + (h • X - X) := by
      rw [mul_smul]
      abel
    rw [e]
    exact (f.strict v d).add_mem (hg' d _ (f.smul_mem_lattice hh hX)) (hh' d X hX)
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨(C.fixer v).inv_mem hg, fun d X hX => ?_⟩
    have e : g⁻¹ • X - X = -(g⁻¹ • (g • X - X)) := by
      rw [smul_sub, inv_smul_smul]
      abel
    rw [e]
    exact (f.strict v d).neg_mem (f.smul_mem_strict ((C.fixer v).inv_mem hg) (hg' d X hX))

/-- Acting trivially on leading terms is moving each lattice into its strict
lattice. -/
theorem mem_kernel_iff (C : Chart R P) (v : ToralPoint D ℚ) (f : C.Coordinates)
    (g : rationalPoints C.G) :
    (C.Fixes v g ∧ ∀ (d : ℚ) (X Y : f.lattice v d), Y.val = g • X.val →
      f.leading v d Y = f.leading v d X) ↔ g ∈ kernel C v f := by
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun d X hX => ?_⟩
    have e := h d ⟨X, hX⟩ ⟨g • X, f.smul_mem_lattice hg hX⟩ rfl
    rw [← sub_eq_zero, ← map_sub, f.leading_zero_iff] at e
    exact e
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun d X Y hY => ?_⟩
    rw [← sub_eq_zero, ← map_sub, f.leading_zero_iff]
    change Y.val - X.val ∈ f.strict v d
    rw [hY]
    exact h d X.val X.property

/-- The kernel of the leading-term action is open: it is a subgroup
containing the open neighbourhood of the identity of fixer elements that move
each lattice into the lattice of depth one higher. -/
theorem isOpen_kernel (C : Chart R P) (v : ToralPoint D ℚ) (f : C.Coordinates) :
    IsOpen {g : rationalPoints C.G | C.Fixes v g ∧
      ∀ (d : ℚ) (X Y : f.lattice v d), Y.val = g • X.val → f.leading v d Y = f.leading v d X} := by
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  obtain ⟨U, hU, h1U, hsub⟩ := exists_nhds_sub_mem_lattice C v f
  have hT : IsOpen (kernel C v f : Set (rationalPoints C.G)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (((isOpen_fixer C v).inter hU).mem_nhds ⟨(C.fixer v).one_mem, h1U⟩) ?_)
    rintro g ⟨hg, hgU⟩
    exact ⟨hg, fun d X hX => f.lattice_add_le_strict one_pos (hsub g hgU d X hX)⟩
  convert hT using 1
  ext g
  exact mem_kernel_iff C v f g

end FixerTopology

/-- On one chart, the elements of the full fixer acting trivially on the
leading terms of all coordinate lattices form an open set. -/
theorem kernelOpen : KernelOpenStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N _ _ _ _ _ f
  exact FixerTopology.isOpen_kernel C v f

end Langlands.Endoscopy.Weighted.Facet
