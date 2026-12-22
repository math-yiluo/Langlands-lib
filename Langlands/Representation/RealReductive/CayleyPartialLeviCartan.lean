import Langlands.Representation.RealReductive.CayleyCorootDescent

/-! # Restriction of a Cartan to a smaller split component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (Q : ParabolicPair R)
  {h : LieSubalgebra ℝ R.lieAlgebra}
set_option maxHeartbeats 1800000
local notation "M" => Q.zeroLevi.identityComponent

/-- Membership in the connected zero Levi Lie algebra uses the same
centralizer and projection tests as for the whole zero Levi. -/
theorem mem_connectedZeroLevi_iff {Y : A} : Y ∈ (M).lieAlgebra ↔
    Y ∈ Q.leviLie ∧ Q.splitProj Y = 0 := by
  rw [Q.zeroLevi.identityComponent_lieAlgebra, Q.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero]

/-- Inclusion of the Lie algebra of the connected zero Levi. -/
def connectedZeroLeviInclusion : (M).lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion fun _ hY => ((Q.mem_connectedZeroLevi_iff.mp hY).1).1

/-- Intersection with the connected zero Levi. This allows a proper
subspace of the Cartan's split part as the split part of `Q`. -/
def partialLeviCartan (h : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ (M).lieAlgebra :=
  h.comap Q.connectedZeroLeviInclusion

/-- The natural inclusion of the intersection into the ambient Cartan. -/
def partialLeviCartanInclusion (h : LieSubalgebra ℝ R.lieAlgebra) : Q.partialLeviCartan h →ₗ[ℝ] h where
  toFun Z := ⟨Q.connectedZeroLeviInclusion Z, Z.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "T" => Q.partialLeviCartan h
local notation "j" => Q.connectedZeroLeviInclusion

variable (hh : R.IsThetaStableCartan h)
  (hle : Q.splitPart ≤ (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

include hle in
theorem splitPart_mem_cartan_of_le {X : R.lieAlgebra} (hX : (X : A) ∈ Q.splitPart) : X ∈ h := by
  obtain ⟨Y,hY,hYX⟩ := hle hX
  exact (show Y = X from Subtype.ext hYX) ▸ hY.1

include hh hle in
theorem cartan_mem_leviLie {Y : R.lieAlgebra} (hY : Y ∈ h) : (Y : A) ∈ Q.leviLie := by
  refine ⟨Y.property, fun X hX => ?_⟩
  exact R.commute_of_mem_cartan hh.1 hY
    (Q.splitPart_mem_cartan_of_le hle (X := ⟨X,Q.splitPart_le hX⟩) hX)

include hh hle in
/-- Every Cartan element is a sum of a vector in the intersection and a
vector of the chosen split part. -/
theorem exists_partialLeviCartan_add_split (Y : h) :
    ∃ (Z : T) (B : R.lieAlgebra), (B : A) ∈ Q.splitPart ∧ j Z + B = (Y : R.lieAlgebra) := by
  let B : R.lieAlgebra := ⟨_, Q.splitPart_le (Q.splitProj_mem ((Y : R.lieAlgebra) : A))⟩
  have hB : (B : A) ∈ Q.splitPart := Q.splitProj_mem _
  have hZ : ((Y : R.lieAlgebra) : A) - (B : A) ∈ (M).lieAlgebra := by
    rw [Q.zeroLevi.identityComponent_lieAlgebra]
    exact Q.mem_zeroLevi_lieAlgebra.mpr
      (Q.sub_splitProj_mem_zeroLeviLieAlgebra (Q.cartan_mem_leviLie hh hle Y.property))
  refine ⟨⟨⟨_,hZ⟩,?_⟩,B,hB,?_⟩
  · exact h.sub_mem Y.property (Q.splitPart_mem_cartan_of_le hle hB)
  · exact Subtype.ext (sub_add_cancel _ _)

include hh hle in
/-- The intersection is a theta-stable Cartan even when the chosen split
part is smaller than the full split part of `h`. -/
theorem isThetaStableCartan_partialLeviCartan : (M).IsThetaStableCartan T := by
  have ht (Z : (M).lieAlgebra) : Z ∈ T ↔ j Z ∈ h := Iff.rfl
  let : IsLieAbelian T := ⟨fun X Y => by
    apply Subtype.ext
    apply Subtype.ext
    exact sub_eq_zero.mpr (R.commute_of_mem_cartan hh.1 ((ht X).mp X.2) ((ht Y).mp Y.2)).eq⟩
  have hθ (Z : (M).lieAlgebra) (hz : Z ∈ T) : (M).lieCartan Z ∈ T := by
    change R.lieCartan (j Z) ∈ h.toSubmodule
    rw [← hh.2]
    exact Submodule.mem_map_of_mem ((ht Z).mp hz)
  refine ⟨⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer T)⟩, le_antisymm ?_ ?_⟩
  · intro X hX
    apply (ht X).mpr
    rw [← hh.1.self_normalizing]
    apply (h.mem_normalizer_iff (j X)).mpr
    intro Y hY
    obtain ⟨Z,B,hB,hY'⟩ := Q.exists_partialLeviCartan_add_split hh hle ⟨Y,hY⟩
    have he : ⁅j X,B⁆ = 0 := Subtype.ext (sub_eq_zero.mpr
      (((Q.mem_leviLie.mp (Q.mem_connectedZeroLevi_iff.mp X.property).1).2 _ hB).eq))
    change j Z + B = Y at hY'
    rw [← hY', lie_add, he, add_zero]
    exact (ht ⁅X,(Z : (M).lieAlgebra)⁆).mp (((T).mem_normalizer_iff X).mp hX _ Z.property)
  · rintro _ ⟨Y,hY,rfl⟩
    exact hθ Y hY
  · intro Y hY
    refine ⟨_,hθ Y hY,Subtype.ext ?_⟩
    simp only [RealReductiveGroup.coe_lieCartan, map_neg, (M).dagger.apply_apply, neg_neg]

variable (P : ParabolicPair R)
  (hP : P.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hQP : Q.splitPart ≤ P.splitPart)

include hP in
/-- The split part of the intersection is exactly the one used by
induction in stages, also after passage to the identity component. -/
theorem componentPair_splitPart_partialLeviCartan :
    (Q.zeroLeviParabolic P hQP).componentPair.splitPart =
      ((T).toSubmodule ⊓ (M).pSpace).map (M).lieAlgebra.toSubmodule.subtype := by
  change P.splitPart ⊓ LinearMap.ker Q.splitProj = _
  refine le_antisymm ?_ ?_
  · rintro X ⟨hX,hz⟩
    have hm : X ∈ (M).lieAlgebra := Q.mem_connectedZeroLevi_iff.mpr
      ⟨⟨P.splitPart_le hX, fun Y hY => P.commute X hX Y (hQP hY)⟩,hz⟩
    let Y : (M).lieAlgebra := ⟨X,hm⟩
    exact ⟨Y,⟨P.splitPart_mem_cartan_of_le hP.le (X := j Y) hX,
      (M).mem_pSpace.mpr (P.dagger_eq X hX)⟩,rfl⟩
  · rintro _ ⟨Y,⟨hY,hp⟩,rfl⟩
    refine ⟨?_,(Q.mem_connectedZeroLevi_iff.mp Y.property).2⟩
    rw [hP]
    exact ⟨j Y, ⟨hY,R.mem_pSpace.mpr ((M).mem_pSpace.mp hp)⟩,rfl⟩

include hP hQP in
/-- Restricting to the connected zero Levi removes exactly the chosen
split dimension. -/
theorem finrank_partialLeviCartan_splitPart :
    Module.finrank ℝ ↥((T).toSubmodule ⊓ (M).pSpace) + Module.finrank ℝ Q.splitPart =
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) := by
  have hs := Q.componentPair_splitPart_partialLeviCartan P hP hQP
  change (Q.zeroLeviParabolic P hQP).splitPart = _ at hs
  have hd := Q.finrank_zeroLeviParabolic_splitPart P hQP
  rw [hs, hP, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq] at hd
  exact hd

include hh hP hQP in
/-- The compact part of the ambient Cartan lies in the intersection with
the connected zero Levi. -/
theorem exists_partialLeviCartanInclusion_eq (X : h) (hX : (X : R.lieAlgebra) ∈ R.realKAlgebra) :
    ∃ Y : T, Q.partialLeviCartanInclusion h Y = X := by
  have hm : ((X : R.lieAlgebra) : A) ∈ (M).lieAlgebra := by
    rw [Q.zeroLevi.identityComponent_lieAlgebra]
    exact Q.mem_zeroLevi_lieAlgebra.mpr ⟨(X : R.lieAlgebra).property, fun H hH =>
      mem_zeroLeviLieAlgebra_of_cartan_compact hh hP X hX H (hQP hH)⟩
  exact ⟨⟨⟨_,hm⟩,X.property⟩,rfl⟩

/-- The commutator of two Levi vectors belongs to the connected zero
Levi Lie algebra. -/
theorem bracket_mem_connectedZeroLevi {X Y : A} (hX : X ∈ Q.leviLie) (hY : Y ∈ Q.leviLie) :
    ⁅X,Y⁆ ∈ (M).lieAlgebra := by
  rw [Q.zeroLevi.identityComponent_lieAlgebra]
  have hb : ⁅X,Y⁆ ∈ Q.leviLie := by
    refine ⟨R.lieAlgebra.lie_mem hX.1 hY.1, fun H hH => ?_⟩
    have hx := (Q.mem_leviLie.mp hX).2 H hH
    have hy := (Q.mem_leviLie.mp hY).2 H hH
    exact (hx.mul_left hy).sub_left (hy.mul_left hx)
  refine Q.mem_zeroLevi_lieAlgebra.mpr ⟨hb.1, fun H hH => ⟨((Q.mem_leviLie.mp hb).2 H hH).eq,?_⟩⟩
  change traceForm (X * Y - Y * X) H = 0
  rw [traceForm_commutator_left, ((Q.mem_leviLie.mp hY).2 H hH).eq, sub_self]
  simp [traceForm]

end Langlands.RealReductive.ParabolicPair
