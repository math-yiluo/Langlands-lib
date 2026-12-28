import Langlands.Endoscopy.Weighted.ToralRootIntegrality
import Langlands.Endoscopy.Weighted.PinnedUnramifiedDescent
import Langlands.Endoscopy.Weighted.IntegralPinnedWeyl
import Langlands.Endoscopy.Weighted.KostantLiftGalois

/-! # Integral root lifts over the unramified splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Geometry.Building SplitIntegralPinning GroupScheme.LocalSplitCell GeometricLie
open LocalGalois LocalGalois.Separable Facet KostantGalois GroupScheme.GaloisPointComparison
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 14000

namespace LocalLevi.ToralModel
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
local notation "K" => SeparableClosure F
local notation "P" => C.P.toSplitPinning
local notation "MK" => baseChanged F (SeparableClosure F) C.M
variable (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))

private theorem fixed_index {σ : Gal(K/F)} (hσ : π.proj σ = 1) (i : (P).rootIndex) :
    (C.P.galoisAction σ).indexEquiv i = i := by
  apply (P).rootDatum.root.injective
  refine ((C.P.galoisAction σ).root_weightMap_apply _ _ i).symm.trans ?_
  change (C.P.galoisAction σ).weightEquiv ((P).rootDatum.root i) = _
  rw [← C.L.root]
  rw [C.levi.action, hσ, map_one]
  rfl

private theorem root_transport (σ : Gal(K/F)) (w : Ga K ⟶ MK) (s : K) :
    σ • overField K C.M (fieldRootPoint w s) =
      overField K C.M (fieldRootPoint (lineConjugate σ w) (σ s)) := by
  have he (f : Ga K ⟶ MK) (t : K) :
      overField K C.M (fieldRootPoint f t) =
        Lie.affineBaseChangeEquiv F K C.M K (simpleRootPoint f t) := by
    rw [overField, MulEquiv.trans_apply, KostantRootMaps.fieldRootPoint_coeff,
      simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
    rfl
  rw [he, he, ← point_simpleRootPoint, KostantGalois.point, MulEquiv.apply_symm_apply]
  rfl

private theorem pos_transport {σ : Gal(K/F)} (hσ : π.proj σ = 1)
    (a : (P).base.support) (s : K) :
    σ • overField K C.M (fieldRootPoint (r.pos a) s) =
      overField K C.M (fieldRootPoint (r.pos a) (σ s)) := by
  rw [root_transport (C := C), lineConjugate_pos σ C.P r (C.levi.pinned σ) (by intros; rfl)
    (a := a) (b := a) (fixed_index (C := C) hσ a.val)]

private theorem neg_transport {σ : Gal(K/F)} (hσ : π.proj σ = 1)
    (a : (P).base.support) (s : K) :
    σ • overField K C.M (fieldRootPoint (r.neg a) s) =
      overField K C.M (fieldRootPoint (r.neg a) (σ s)) := by
  rw [root_transport (C := C), lineConjugate_neg σ C.P r (C.levi.pinned σ) C.weylM
    (by intros; rfl) (a := a) (b := a) (fixed_index (C := C) hσ a.val)]

/-- Integral group elements fixed over the field cut out by the unramified quotient. -/
def fixedIntegral : Subgroup (rationalPoints MK) where
  carrier := {g | g ∈ A.splitModel.integralPoints ∧
    ∀ σ : Gal(K/F), π.proj σ = 1 → σ • overField K C.M g = overField K C.M g}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨mul_mem hg.1 hh.1, fun σ hσ => ?_⟩
    rw [map_mul, smul_mul', hg.2 σ hσ, hh.2 σ hσ]
  inv_mem' := by
    intro g hg
    refine ⟨inv_mem hg.1, fun σ hσ => ?_⟩
    rw [map_inv, smul_inv', hg.2 σ hσ]

theorem exists_fixedLift (h : C.Integral) (i : C.P.rootIndex) :
    Nonempty (KostantRootMaps.RootLift P A.fixedIntegral i) := by
  obtain ⟨r⟩ : Nonempty (KostantRootMaps P (fun _ => 1)) :=
    PinnedOrbit.rootMaps C.weylM (by simp)
  refine r.exists_rootLift _ (fun a => ?_) i
  obtain ⟨I, hI, j, φ, hj, hm, hφ⟩ := A.exists_splitTorus
  refine ⟨r.weyl_mem A.splitModel (A.reductive.baseChange _) j hj hm φ hφ
    C.weylM (by simp) a (by simp) (A.primitive h a), fun σ hσ => ?_⟩
  rw [r.weylPoint_eq, map_mul, map_mul, smul_mul', smul_mul', neg_transport (C := C) r hσ a,
    pos_transport (C := C) r hσ a, map_neg, map_one]

variable {i : C.P.toSplitPinning.rootIndex}
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral i)

theorem upper_transport {σ : Gal(K/F)} (hσ : π.proj σ = 1) (s : K) :
    σ • overField K C.M (fieldRootPoint (N.upperMap r) s) =
      overField K C.M (fieldRootPoint (N.upperMap r) (σ s)) := by
  simp only [KostantRootMaps.RootLift.upperMap, KostantRootMaps.RootLift.fieldRootPoint_conjugateMap,
    map_mul, map_inv, smul_mul', smul_inv']
  rw [N.mem.2 σ hσ, pos_transport (C := C) r hσ N.source s]

theorem lower_transport {σ : Gal(K/F)} (hσ : π.proj σ = 1) (s : K) :
    σ • overField K C.M (fieldRootPoint (N.lowerMap r) s) =
      overField K C.M (fieldRootPoint (N.lowerMap r) (σ s)) := by
  simp only [KostantRootMaps.RootLift.lowerMap, KostantRootMaps.RootLift.fieldRootPoint_conjugateMap,
    map_mul, map_inv, smul_mul', smul_inv']
  rw [N.mem.2 σ hσ, neg_transport (C := C) r hσ N.source s]

end LocalLevi.ToralModel
end Langlands.Endoscopy.Weighted
