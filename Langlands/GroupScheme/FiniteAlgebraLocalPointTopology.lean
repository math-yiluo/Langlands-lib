import Langlands.GroupScheme.FiniteAlgebraRationalTopology
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Points of the unit group scheme of a finite algebra over a topological field

Let `k` be a field, `A` a finite-dimensional `k`-algebra with basis `b`, and
`G = FiniteAlgebraUnits.groupScheme b` its unit group scheme. For a commutative `k`-algebra `B`,
the Library identifies the points `G(B)` with the units of `B ⊗[k] A`
(`FiniteAlgebraUnits.affinePointsEquiv`).

This module computes the basis coordinates of the unit attached to a point as values of regular
functions (`repr_affinePointsEquiv`). Hence, when `B` is a topological ring and `C` is a
`B`-algebra with its `B`-module topology, for every `B`-algebra isomorphism
`s : B ⊗[k] A ≃ₐ[B] C` the composite `G(B) → (B ⊗[k] A)ˣ → Cˣ` is continuous
(`continuous_pointChart`). When `B` is moreover a nontrivial, locally compact, Hausdorff, second
countable topological ring and `C` is a finite free `B`-algebra with its module topology, the
composite is an isomorphism of topological groups (`pointChartHomeomorph`), by the open mapping
theorem.
-/

noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Opposite _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace Langlands.GroupScheme.FiniteAlgebraUnits

open Langlands.AlgebraicGeometry.PointTopology

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {n : ℕ} (b : Module.Basis (Fin n) k A)
variable (B : Type u) [CommRing B] [Algebra k B]

/-- The point attached to a unit `x` of `B ⊗[k] A` is the spectrum map of the coefficient
homomorphism of `x`. -/
theorem affinePointsEquiv_symm_eq_map_of (x : (B ⊗[k] A)ˣ) :
    (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) B)).symm x =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (unitCoefficientMap b x)).op := by
  apply (affinePointsEquiv b _).injective
  rw [MulEquiv.apply_symm_apply]
  have h := Corepresented.affinePointsEquiv_map (functor k A) (corepresentableBy b)
    (CommAlgCat.of (CommRingCat.of k) B) (CommAlgCat.ofHom (unitCoefficientMap b x))
  exact (h.trans (algebraicPoint_unitCoefficientMap b x)).symm

/-- Regular functions evaluated at the point attached to a unit `x` are values of the
coefficient homomorphism of `x`. -/
theorem affinePointEvaluation_affinePointsEquiv_symm (x : (B ⊗[k] A)ˣ)
    (a : Γ((groupScheme b).X.left, ⊤)) :
    (groupScheme b).affinePointEvaluation (CommAlgCat.of (CommRingCat.of k) B)
      ((affinePointsEquiv b _).symm x) a =
      unitCoefficientMap b x ((Scheme.ΓSpecIso (CommRingCat.of (candidateRing b))).hom a) := by
  rw [affinePointsEquiv_symm_eq_map_of]
  change (((Spec.map (CommRingCat.ofHom (unitCoefficientMap b x).toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom) a) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-- The regular function on `G` given by the `i`-th basis coordinate. -/
def coordinateFunction (i : Fin n) : Γ((groupScheme b).X.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (candidateRing b))).inv
    (algebraMap (coordinateRing k n) (candidateRing b) (MvPolynomial.X i))

/-- The `i`-th basis coordinate of the unit attached to a point is the value of the `i`-th
coordinate function at the point. -/
theorem repr_affinePointsEquiv
    (y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) (i : Fin n) :
    (b.baseChange B).repr (affinePointsEquiv b _ y : B ⊗[k] A) i =
      (groupScheme b).affinePointEvaluation _ y (coordinateFunction b i) := by
  have h := affinePointEvaluation_affinePointsEquiv_symm b B (affinePointsEquiv b _ y)
    (coordinateFunction b i)
  rw [MulEquiv.symm_apply_apply] at h
  have hc : (Scheme.ΓSpecIso (CommRingCat.of (candidateRing b))).hom (coordinateFunction b i) =
      algebraMap (coordinateRing k n) (candidateRing b) (MvPolynomial.X i) := by
    rw [coordinateFunction]
    exact Iso.inv_hom_id_apply _ _
  rw [h, hc, unitCoefficientMap_algebraMap]
  simp [coefficientMap]

section Topology

variable [TopologicalSpace B] [IsTopologicalRing B]
variable {C : Type u} [Ring C] [Algebra B C] [Module.Finite B C] [TopologicalSpace C]
  [IsModuleTopology B C]

/-- The topology of `B` on the coefficient object `CommAlgCat.of k B`. -/
local instance coefficientTopology : TopologicalSpace (CommAlgCat.of (CommRingCat.of k) B) :=
  inferInstanceAs (TopologicalSpace B)

local instance coefficientTopologicalRing :
    IsTopologicalRing (CommAlgCat.of (CommRingCat.of k) B) :=
  inferInstanceAs (IsTopologicalRing B)

/-- The evaluation topology on the points `G(B)`. -/
local instance pointTopology :
    TopologicalSpace ((groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :=
  (groupScheme b).affinePointsTopologicalSpace _

local instance pointContinuousInv :
    ContinuousInv ((groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :=
  (groupScheme b).affinePointsContinuousInv _

/-- The unit of `B ⊗[k] A` attached to a point of `G(B)`. -/
def pointUnit (y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :
    (B ⊗[k] A)ˣ :=
  affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) B) y

/-- The `i`-th coordinate of a point of `G(B)`, as an element of `B`. -/
def pointCoordinate (y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B))
    (i : Fin n) : B :=
  (groupScheme b).affinePointEvaluation (CommAlgCat.of (CommRingCat.of k) B) y
    (coordinateFunction b i)

omit [TopologicalSpace B] [IsTopologicalRing B] in
theorem repr_pointUnit
    (y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) (i : Fin n) :
    (b.baseChange B).repr (pointUnit b B y : B ⊗[k] A) i = pointCoordinate b B y i :=
  repr_affinePointsEquiv b B y i

omit [IsTopologicalRing B] in
theorem continuous_pointCoordinate (i : Fin n) :
    Continuous fun y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B) =>
      pointCoordinate b B y i :=
  (groupScheme b).continuous_affinePointEvaluation (CommAlgCat.of (CommRingCat.of k) B)
    (coordinateFunction b i)

omit [Module.Finite B C] [IsTopologicalRing B] in
/-- For a `B`-algebra isomorphism `s : B ⊗[k] A ≃ₐ[B] C`, with `C` carrying its `B`-module
topology, the image in `C` of the unit attached to a point depends continuously on the point. -/
theorem continuous_pointUnit_val (s : B ⊗[k] A ≃ₐ[B] C) :
    Continuous fun y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B) =>
      s (pointUnit b B y : B ⊗[k] A) := by
  have := IsModuleTopology.toContinuousAdd B C
  have : ContinuousSMul B C := IsModuleTopology.toContinuousSMul B C
  have hsum : (fun y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B) =>
      s (pointUnit b B y : B ⊗[k] A)) = fun y =>
      ∑ i, pointCoordinate b B y i • s (b.baseChange B i) := by
    funext y
    conv_lhs => rw [← (b.baseChange B).sum_repr (pointUnit b B y : B ⊗[k] A)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ∀ (c : B) (x : B ⊗[k] A), s (c • x) = c • s x from
      fun c x => s.toLinearEquiv.map_smul c x, repr_pointUnit]
  rw [hsum]
  exact continuous_finsetSum _ fun i _ => (continuous_pointCoordinate b B i).smul continuous_const

/-- The chart `G(B) → Cˣ`: the unit attached to a point, transported by `s`. -/
def pointChart (s : B ⊗[k] A ≃ₐ[B] C) :
    (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B) ≃* Cˣ :=
  (affinePointsEquiv b (CommAlgCat.of (CommRingCat.of k) B)).trans
    (Units.mapEquiv s.toRingEquiv.toMulEquiv)

omit [TopologicalSpace B] [IsTopologicalRing B] [Module.Finite B C] [TopologicalSpace C]
  [IsModuleTopology B C] in
theorem coe_pointChart (s : B ⊗[k] A ≃ₐ[B] C)
    (y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :
    (pointChart b B s y : C) = s (pointUnit b B y : B ⊗[k] A) := rfl

/-- The chart `G(B) → Cˣ` is continuous. -/
theorem continuous_pointChart [IsAffine (groupScheme b).X.left] (s : B ⊗[k] A ≃ₐ[B] C) :
    Continuous (pointChart b B s) := by
  have := IsModuleTopology.isTopologicalRing B C
  refine Units.continuous_iff.mpr ⟨continuous_pointUnit_val b B s, ?_⟩
  have h := (continuous_pointUnit_val b B s).comp
    (continuous_inv : Continuous fun y :
      (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B) => y⁻¹)
  refine h.congr fun y => ?_
  change s (pointUnit b B y⁻¹ : B ⊗[k] A) = ((pointChart b B s y)⁻¹ : Cˣ)
  rw [← map_inv]
  rfl

section Homeomorph

variable [Nontrivial B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
  [Module.Free B C]

local instance coefficientT2 : T2Space (CommAlgCat.of (CommRingCat.of k) B) :=
  inferInstanceAs (T2Space B)
local instance coefficientLocallyCompact :
    LocallyCompactSpace (CommAlgCat.of (CommRingCat.of k) B) :=
  inferInstanceAs (LocallyCompactSpace B)
local instance coefficientSecondCountable :
    SecondCountableTopology (CommAlgCat.of (CommRingCat.of k) B) :=
  inferInstanceAs (SecondCountableTopology B)

omit [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B] in
/-- A finite free `B`-module with its module topology is homeomorphic to `Fin m → B` through the
coordinates of a basis. -/
theorem exists_coordinateHomeomorph :
    ∃ m : ℕ, Nonempty (C ≃ₜ (Fin m → B)) := by
  have := IsModuleTopology.toContinuousAdd B C
  let bC := Module.finBasis B C
  refine ⟨Module.finrank B C, ⟨?_⟩⟩
  exact { toEquiv := bC.equivFun.toEquiv
          continuous_toFun := IsModuleTopology.continuous_of_linearMap bC.equivFun.toLinearMap
          continuous_invFun :=
            IsModuleTopology.continuous_of_linearMap bC.equivFun.symm.toLinearMap }

omit [SecondCountableTopology B] in
include B in
/-- A finite free `B`-module with its module topology is Hausdorff and locally compact. -/
theorem t2Space_and_locallyCompactSpace : T2Space C ∧ LocallyCompactSpace C := by
  obtain ⟨m, ⟨h⟩⟩ := exists_coordinateHomeomorph B (C := C)
  exact ⟨h.isEmbedding.t2Space, h.isClosedEmbedding.locallyCompactSpace⟩

/-- For a locally compact, second countable, Hausdorff topological ring `B` and a `B`-algebra
isomorphism `s : B ⊗[k] A ≃ₐ[B] C` onto a finite free `B`-algebra with its module topology, the
chart `G(B) → Cˣ` is an isomorphism of topological groups. -/
def pointChartHomeomorph [IsAffine (groupScheme b).X.left] (s : B ⊗[k] A ≃ₐ[B] C) :
    (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B) ≃ₜ* Cˣ where
  toMulEquiv := pointChart b B s
  continuous_toFun := continuous_pointChart b B s
  continuous_invFun := by
    have := IsModuleTopology.isTopologicalRing B C
    obtain ⟨hT2, hLC⟩ := t2Space_and_locallyCompactSpace B (C := C)
    have : ContinuousMul C := inferInstance
    have : T1Space C := T2Space.t1Space
    have : T2Space Cˣ := inferInstance
    have : R1Space Cˣ := T2Space.r1Space
    have : LocallyCompactSpace Cˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
    have : BaireSpace Cˣ := BaireSpace.of_t2Space_locallyCompactSpace
    have : IsTopologicalGroup
        ((groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :=
      (groupScheme b).affinePointsIsTopologicalGroup _
    have : LocallyCompactSpace
        ((groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :=
      (groupScheme b).affinePointsLocallyCompactSpace _
    have : SecondCountableTopology
        ((groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :=
      (groupScheme b).affinePointsSecondCountableTopology _
    exact (pointChart b B s).toEquiv.continuous_symm_iff.mpr
      ((pointChart b B s).toMonoidHom.isOpenMap_of_sigmaCompact (pointChart b B s).surjective
        (continuous_pointChart b B s))

@[simp]
theorem pointChartHomeomorph_apply [IsAffine (groupScheme b).X.left] (s : B ⊗[k] A ≃ₐ[B] C)
    (y : (groupScheme b).affinePoints (CommAlgCat.of (CommRingCat.of k) B)) :
    pointChartHomeomorph b B s y = pointChart b B s y := rfl

end Homeomorph

end Topology

end Langlands.GroupScheme.FiniteAlgebraUnits
