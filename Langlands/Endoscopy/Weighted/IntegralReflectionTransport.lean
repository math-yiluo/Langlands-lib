import Langlands.Endoscopy.Weighted.KostantBinary
import Langlands.Endoscopy.Weighted.KostantCorrectionRankOne

/-! # Transport of a simple root and its coroot by integral Weyl representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.LocalSplitCell GroupScheme.SplitExistence Geometry.Building.SplitIntegralPinning
open GeometricLie KostantTransition
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

namespace KostantRootMaps
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
    (r : KostantRootMaps p c) (a : p.base.support)

/-- A normalizer representative in the given subgroup carrying a simple
root and its coroot to the indicated pair. -/
structure RootLift (p : SplitPinning G) (U : Subgroup (rationalPoints G)) (i : p.rootIndex) where
  source : p.base.support
  n : rationalPoints G
  mem : n ∈ U
  σ : p.torus ≅ p.torus
  normalizes : IsNormalizingPoint p.inclusion n σ
  root : characterAut σ (p.rootDatum.root source) = p.rootDatum.root i
  coroot : p.rootDatum.coroot source ≫ σ.hom = p.rootDatum.coroot i

def simpleReflection (a : p.base.support) : p.torus ≅ p.torus :=
  latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) (pairing_two a)

theorem simpleReflection_root (i : p.rootIndex) :
    characterAut (simpleReflection a) (p.rootDatum.root i) =
      p.rootDatum.root (p.rootDatum.reflectionPerm a i) := by
  rw [simpleReflection, characterAut_latticeReflectionIso, ← p.isRootDatum.1,
    RootPairing.root_reflectionPerm, RootPairing.reflection_apply]
  rfl

theorem simpleReflection_coroot (i : p.rootIndex) :
    p.rootDatum.coroot i ≫ (simpleReflection a).hom =
      p.rootDatum.coroot (p.rootDatum.reflectionPerm a i) := by
  rw [simpleReflection, latticeReflectionIso_hom, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, eq_gmEndEquiv_zsmul k (p.rootDatum.coroot i ≫ p.rootDatum.root a),
    Preadditive.zsmul_comp, Category.id_comp, ← latticePairing_apply, ← p.isRootDatum.1,
    RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot]
  rfl

theorem exists_rootLift (U : Subgroup (rationalPoints G))
    (hm : ∀ a, (LocalSplitCell.weylPoint (r.pos a) (r.neg a) : rationalPoints G) ∈ U)
    (i : p.rootIndex) :
    Nonempty (RootLift p U i) := by
  let := p.isReduced
  refine p.base.induction_reflect i (p := fun j => Nonempty (RootLift p U j)) ?_ ?_ ?_
  · rintro j ⟨h⟩
    let a := h.source
    refine ⟨⟨a, _, U.mul_mem h.mem (hm a), simpleReflection a ≪≫ h.σ,
      h.normalizes.mul (KostantTransition.normalizes r a), ?_, ?_⟩⟩
    · change characterAut h.σ (characterAut (simpleReflection a) (p.rootDatum.root a)) = _
      rw [simpleReflection_root, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
        map_neg, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, h.root]
    · rw [Iso.trans_hom, ← Category.assoc, simpleReflection_coroot,
        RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self, Preadditive.neg_comp,
        RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self, h.coroot]
  · intro j hj
    exact ⟨⟨⟨j, hj⟩, 1, U.one_mem, Iso.refl _, IsNormalizingPoint.one,
      Category.id_comp (p.rootDatum.root j), Category.comp_id (p.rootDatum.coroot j)⟩⟩
  · rintro j m ⟨h⟩ hm'
    let a : p.base.support := ⟨m, hm'⟩
    refine ⟨⟨h.source, _, U.mul_mem (hm a) h.mem, h.σ ≪≫ simpleReflection a,
      (KostantTransition.normalizes r a).mul h.normalizes, ?_, ?_⟩⟩
    · change characterAut (simpleReflection a) (characterAut h.σ (p.rootDatum.root h.source)) = _
      rw [h.root, simpleReflection_root]
    · rw [Iso.trans_hom, ← Category.assoc, h.coroot, simpleReflection_coroot]

theorem weylPoint_eq : (LocalSplitCell.weylPoint (r.pos a) (r.neg a) : rationalPoints G) =
    fieldRootPoint (r.neg a) (-1) * fieldRootPoint (r.pos a) 1 * fieldRootPoint (r.neg a) (-1) := by
  rw [weylPoint_eq_rootPoints, fieldRootPoint, fieldRootPoint, map_neg, map_one]

end KostantRootMaps

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "K" => SeparableClosure F

namespace GeometricLie
variable (B : IntegralModel ↥𝒪[F] F G)

/-- Geometric points preserving the full geometric Lie lattice. -/
def latticeFixer : Subgroup (Points K G) where
  carrier := {g | ∀ X, g • X ∈ LocalModel.geometricLattice B ↔ X ∈ LocalModel.geometricLattice B}
  one_mem' X := by rw [one_smul]
  mul_mem' {g h} hg hh X := by rw [mul_smul, hg, hh]
  inv_mem' {g} hg X := by rw [← hg (g⁻¹ • X), smul_inv_smul]

theorem primitive_smul {g : Points K G} (hg : g ∈ latticeFixer B)
    {X : Additive (lieKernel G K)} (h : LocalModel.Primitive B X) : LocalModel.Primitive B (g • X) := by
  intro t
  change t • adjoint G K g X ∈ _ ↔ _
  rw [← map_smul]
  exact (hg _).trans (h t)

theorem IntegralDirection.conjugate {B : IntegralModel ↥𝒪[F] F G} {f : K → Points K G}
    (h : IntegralDirection B f) {g : Points K G} (hg : g ∈ latticeFixer B) :
    IntegralDirection B (fun t => g * f t * g⁻¹) := by
  intro t ht X
  exact (latticeFixer B).mul_mem ((latticeFixer B).mul_mem hg
    (show f t ∈ latticeFixer B from h t ht)) ((latticeFixer B).inv_mem hg) X
end GeometricLie

namespace Facet.TestPinning
attribute [local instance] affineBaseChange
variable {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {C : LocalLevi π ρ S} (A : TestPinning C)

theorem exists_rootLift (hC : C.Integral) (h₂ : (2 : K) ≠ 0) (i : A.p.rootIndex) :
    Nonempty (KostantRootMaps.RootLift A.p.toSplitPinning
      ((latticeFixer C.B).comap (overField K C.G).toMonoidHom) i) := by
  refine A.m.exists_rootLift _ (fun a => ?_) i
  obtain ⟨hp, hn⟩ := A.integralDirections hC h₂ a
  rw [A.m.weylPoint_eq, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_mul]
  have hp' : overField K C.G (fieldRootPoint (A.m.pos a) 1) ∈ latticeFixer C.B :=
    hp 1 (by simp)
  have hn' : overField K C.G (fieldRootPoint (A.m.neg a) (-1)) ∈ latticeFixer C.B :=
    hn (-1) (by simp)
  exact mul_mem (mul_mem hn' hp') hn'

end Facet.TestPinning
end Langlands.Endoscopy.Weighted
