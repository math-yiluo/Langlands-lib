import Langlands.Endoscopy.Weighted.SplitLeviLattice
import Langlands.Endoscopy.Weighted.FacetHyperspecialIntegralLift
import Langlands.Endoscopy.Weighted.PinnedRoots

/-! # Integral simple Weyl representatives for unit-scaled root maps -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalSplitCell
open Geometry.Building SplitIntegralPinning LocalGalois Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 14000

namespace KostantRootMaps
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}

/-- Use the actual positive tangents as pinned vectors by dividing the
trivializations by the scaling units. -/
def tangentPinning (hc : ∀ i, IsUnit (c i : k)) : SplitPinning G :=
  { p with pinning := { trivialization := fun i =>
      (LinearEquiv.smulOfUnit (hc i).unit⁻¹).trans (p.pinning.trivialization i) } }

theorem tangentPinning_vector (hc : ∀ i, IsUnit (c i : k)) (i : p.base.support) :
    (tangentPinning hc).pinning.rootVector i = (c i : k)⁻¹ • p.pinning.rootVector i := by
  change (p.pinning.trivialization i (((hc i).unit⁻¹ : kˣ) • (1 : k))).val = _
  rw [p.pinning.trivialization_apply_val, Units.smul_def, smul_eq_mul, mul_one,
    Units.val_inv_eq_inv_val, IsUnit.unit_spec]

/-- The same pair of maps has coefficient one in the tangent pinning. -/
def tangentMaps (r : KostantRootMaps p c) (hc : ∀ i, IsUnit (c i : k)) :
    KostantRootMaps (tangentPinning hc) (fun _ => 1) where
  pos := r.pos
  neg := r.neg
  pos_weight := r.pos_weight
  neg_weight := r.neg_weight
  relation := r.relation
  tangent i := by
    change ((1 : ℤ) : k) • _ = (tangentPinning hc).pinning.rootVector i
    rw [Int.cast_one, one_smul, tangentPinning_vector, ← r.tangent i,
      inv_smul_smul₀ (hc i).ne_zero]

variable {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Algebra R k]
    [IsFractionRing R k]

omit [IsDomain R] [IsLocalRing R] [IsFractionRing R k] in
private theorem unit_mul_mem_iff (n : ℤ) (hR : IsUnit (n : R)) (hk : IsUnit (n : k)) (z : k) :
    z * (n : k)⁻¹ ∈ (algebraMap R k).range ↔ z ∈ (algebraMap R k).range := by
  have hin : (n : k) ∈ (algebraMap R k).range := ⟨n, map_intCast _ _⟩
  have hi : (n : k)⁻¹ ∈ (algebraMap R k).range := by
    refine ⟨(hR.unit⁻¹ : Rˣ).val, ?_⟩
    apply (mul_left_cancel₀ hk.ne_zero)
    conv_lhs => lhs; rw [← map_intCast (algebraMap R k) n, ← hR.unit_spec]
    rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ hk.ne_zero]
  refine ⟨fun h => ?_, fun h => (algebraMap R k).range.mul_mem h hi⟩
  simpa only [mul_assoc, inv_mul_cancel₀ hk.ne_zero, mul_one] using
    (algebraMap R k).range.mul_mem h hin

/-- A primitive pinning and unit scalings give integral simple representatives. -/
theorem weyl_mem (r : KostantRootMaps p c) (M : IntegralModel R k G) (hm : IsReductive M.group)
    {I : Type u} [Fintype I] (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ M.group)
    (hj : IsClosedSubgroup j) (hmax : IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j)
    (φ : splitTorus (Spec (CommRingCat.of k)) I ≅ p.torus.toGrp)
    (hφ : M.genericSplitTorusHom j = φ.hom ≫ p.inclusion)
    (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k)) (hc : ∀ i, IsUnit (c i : k))
    (a : p.base.support) (hu : IsUnit (c a : R))
    (hp : ∀ z : k, (GenericLie.equiv R G).symm (z • p.pinning.rootVector a) ∈ M.lieLattice ↔
      z ∈ (algebraMap R k).range) : LocalSplitCell.weylPoint (r.pos a) (r.neg a) ∈ M.integralPoints := by
  classical
  have ht : ∀ z : k, (GenericLie.equiv R G).symm
      (z • (tangentPinning hc).pinning.rootVector a) ∈ M.lieLattice ↔ z ∈ (algebraMap R k).range := by
    intro z
    rw [tangentPinning_vector, smul_smul, hp, unit_mul_mem_iff _ hu (hc a)]
  obtain ⟨hpos, hneg⟩ := PinnedOrbit.kostantRootPoints_mem_integralPoints M hm j hj hmax
    (tangentPinning hc) (CommGroupScheme.isoOfGroupIso (T := splitTorus.commGroupScheme _ I) φ)
    (by exact hφ) (PinnedOrbit.two_ne_zero (p := p) hw a) (r.tangentMaps hc) a ht
  rw [weylPoint_eq_rootPoints]
  have e1 : rootPoint (r.pos a) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) 1 =
      fieldRootPoint (r.pos a) 1 := by rw [fieldRootPoint, map_one]
  have e2 : rootPoint (r.neg a) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (-1) =
      fieldRootPoint (r.neg a) (-1) := by rw [fieldRootPoint, map_neg, map_one]
  rw [e1, e2]
  exact mul_mem (mul_mem hneg hpos) hneg

end KostantRootMaps

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

/-- The simple Weyl points of an integral family are integral over the separable closure. -/
theorem weyl_mem (h : U.Integral) (A : C.ToralModel) (a : C.P.base.support) :
    LocalSplitCell.weylPoint (U.r.pos a) (U.r.neg a) ∈ A.splitModel.integralPoints := by
  obtain ⟨I, hI, j, φ, hj, hm, hφ⟩ := A.exists_splitTorus
  have hu : IsUnit (U.c a : 𝒪[F]) := by
    apply isUnit_of_map_unit (IsLocalRing.residue ↥𝒪[F])
    rw [map_intCast]
    exact h.units a
  have hu' : IsUnit (U.c a : O) := by
    rw [← map_intCast (algebraMap ↥𝒪[F] O)]
    exact hu.map _
  exact U.r.weyl_mem A.splitModel (A.reductive.baseChange _) j hj hm φ hφ C.weylM U.units
    a hu' (A.primitive h.pinning a)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
