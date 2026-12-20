import Langlands.Endoscopy.Weighted.LiePinnedLevi
import Langlands.Endoscopy.Weighted.LieIntegralTorus

/-! # The integral torus in pinned coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open StarActionFiniteStage LieTorusTwist LieLatticePoints Multiplicative LieIntegralChart
open Ramification.Local Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

variable {F L K : Type} [Field F] [Field L] [Algebra F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K]

/-- A splitting over an intermediate field suffices to trivialize the twist's
    ordinary action on automorphisms fixing that field. -/
theorem DiagramPinned.action_of_fixed [IsGalois F L] [IsGalois F K]
    (N : DiagramPinned F K) (E : IntermediateField F L)
    (hE : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj N.pin.torus).toGrp)
    (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj N.pin.torus).toGrp)
    (σ : L ≃ₐ[F] L) (hσ : ∀ x : E, σ x = x) : N.finiteAction hL σ = 1 := by
  obtain ⟨τ, rfl⟩ := restriction_surjective F L K σ
  rw [finiteAction_restrict]
  apply RootPairing.Equiv.coweightHom_injective N.pin.rootDatum
  apply MulOpposite.unop_injective
  apply LinearEquiv.ext
  intro y
  change cocharacterLattice.galoisRepresentation F K N.pin.torus τ⁻¹ y = y
  obtain ⟨z, rfl⟩ := (cocharacterLattice.towerExtension_bijective F L K N.pin.torus hL).surjective y
  refine (cocharacterLattice.towerExtension_galois F L K N.pin.torus hL (galoisMap F L K τ⁻¹) τ⁻¹
    (fun x => ((τ⁻¹).restrictNormal_commutes L x).symm) z).symm.trans ?_
  apply congrArg (cocharacterLattice.towerExtension F L K N.pin.torus)
  obtain ⟨a, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E L N.pin.torus hE).surjective z
  have h := cocharacterLattice.towerExtension_galois F E L N.pin.torus hE 1
    (galoisMap F L K τ⁻¹) (fun x => by
      rw [map_inv]
      apply (galoisMap F L K τ).injective
      exact ((galoisMap F L K τ).apply_symm_apply _).trans (hσ x).symm) a
  rw [map_one] at h
  exact h.symm

private theorem on_basis {Λ I : Type} [AddCommGroup Λ] (b : Module.Basis I ℤ Λ)
    (f g : Multiplicative Λ →* Kˣ) (h : ∀ i, f (ofAdd (b i)) = g (ofAdd (b i))) (x : Λ) :
    f (ofAdd x) = g (ofAdd x) := by
  have e : (MonoidHom.toAdditiveRight f).toIntLinearMap =
      (MonoidHom.toAdditiveRight g).toIntLinearMap := b.ext (fun i => congrArg Additive.ofMul (h i))
  exact congrArg Additive.toMul (DFunLike.congr_fun e x)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (O : LocalField.TopologicalData F L) (N : DiagramPinned F K)
  (H : LocalFieldIntegralModel F N.group)

/-- A closed split torus in the extended integral model, with generic
    coordinates on a basis of the actual pinned torus. Its splitting is
    already defined over the inertia fixed field. -/
structure LiePinnedIntegral where
  split : IsSplitTorus ((CommGroupScheme.baseChange
    (algebraBaseMap F (IntermediateField.fixedField (inertia O F)))).obj N.pin.torus).toGrp
  index : Type
  [finite : Finite index]
  torus : splitTorus (Spec (CommRingCat.of ↥O.Integers)) index ⟶ (lieModelExtension O H).group
  closed : IsClosedSubgroup torus
  basis : Module.Basis index ℤ N.datum.X
  compare : ∀ v : index → Kˣ, ∃ t : Lie.AffinePoints N.pin.toSplitPinning.torus.toGrp K,
    generic O H torus K v = Lie.affineBaseChangeEquiv F K N.group K
      (t ≫ N.pin.toSplitPinning.inclusion.hom.hom) ∧
    ∀ j, Lie.characterValue (basis j) t = v j

attribute [instance] LiePinnedIntegral.finite

namespace LiePinnedIntegral

variable {N H O} (B : LiePinnedIntegral O N H)

include B in
theorem split_L : IsSplitTorus ((CommGroupScheme.baseChange
    (algebraBaseMap F L)).obj N.pin.torus).toGrp := by
  let E := IntermediateField.fixedField (inertia O F)
  exact IsSplitTorus.of_iso (groupTowerIsoOf (algebraBaseMap F E) (algebraBaseMap E L)
    (algebraBaseMap F L) Lie.algebraBaseMap_tower N.pin.torus.toGrp)
      (B.split.baseChange (algebraBaseMap E L))

variable [IsGalois F L] [IsGalois F K]

theorem unramified (σ : inertia O F) (χ : N.datum.X) :
    (N.twist B.split_L).weights σ.val χ = χ := by
  change (N.finiteAction B.split_L σ.val).weightMap χ = χ
  rw [N.action_of_fixed _ B.split B.split_L σ.val
    (fun x => (IntermediateField.mem_fixedField_iff _ _).mp x.property _ σ.property)]
  rfl

theorem equivariant (τ : K ≃ₐ[F] K) (a : LieLatticePoints (galoisMap F L K) K
    (N.twist B.split_L).weights) :
    incl O H B.torus (N.twist B.split_L).weights B.basis K (τ • a) =
      GaloisPoint.conjugate F K N.group τ
        (incl O H B.torus (N.twist B.split_L).weights B.basis K a) := by
  refine N.torus_equivariant _ LinearMap.id (N.twist_weights B.split_L)
    (incl O H B.torus (N.twist B.split_L).weights B.basis K) ?_ τ a
  intro z
  let v := coords _ _ (N.twist B.split_L).weights z
  obtain ⟨t, ht, hv⟩ := B.compare (fun j => v (ofAdd (B.basis j)))
  refine ⟨t, ht, ?_⟩
  let f : Multiplicative N.datum.X →* Kˣ :=
    (Units.map (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom.toMonoidHom).comp
      (characterLattice.pointCharacters N.pin.toSplitPinning.torus _ t)
  exact on_basis B.basis f v hv

variable {M : DiagramPinned F K} (P : LiePinnedLevi M N)
  {U : LieTorusTwist M.datum (L ≃ₐ[F] L)}
  (hu : ∀ (τ : K ≃ₐ[F] K) χ, characterLattice.galoisRepresentation F K M.pin.torus τ χ =
    (U.pin (galoisMap F L K τ)).weightMap χ)

/-- Use the ambient geometric characters for the integral chart of the Levi. -/
def roots : LieAmbientRoots U N.datum.X := P.ambientRoots B.split_L hu

include B P hu in
theorem pin_unramified (σ : inertia O F) : U.pin σ.val = 1 :=
  P.pin_eq_one B.split_L hu σ.val (B.unramified σ)

end LiePinnedIntegral
end Langlands.Endoscopy.Weighted
