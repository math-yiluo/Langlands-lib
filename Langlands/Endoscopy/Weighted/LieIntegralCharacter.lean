import Langlands.Endoscopy.Weighted.LieIntegralTorus

/-! # The Lie multiplier on the integral torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open Nonstandard ConnectedCentreDatum StableOrbit LieOrbitFactor LieLatticePoints LieTorusTwist
open ClassFieldTheory.Local Multiplicative Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj ValuativeRel

universe u i j

namespace LieOrbitFactor

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {S : Type*} [Group S] [MulDistribMulAction Γ S]
  {V : Type*} [MulAction Γ V] [MulAction S V] [SMulDistribClass Γ S V]
  {x : MulAction.fixedPoints Γ V} {A : Type*} [CommGroup A] [MulDistribMulAction Γ A]
  (d : LieOrbitFactor S x A) (hc : Subgroup.center S ≤ isotropy S x)
  {R : Type*} [Group R] (f : R →* S ⧸ Subgroup.center S)
  (hf : ∀ g : R, ∃ t : adjointLifts Γ S, f g = QuotientGroup.mk' (Subgroup.center S) t.val)

/-- Pull the adjoint character back along a map with rational adjoint image. -/
def pullCharacter : R →* ℂˣ :=
  MonoidHom.mk' (fun g => d.adjointCharacter hc (hf g).choose) (by
    intro g h
    rw [← map_mul]
    apply d.adjointCharacter_eq
    apply QuotientGroup.eq.mp
    change QuotientGroup.mk' (Subgroup.center S) ((hf g).choose.val * (hf h).choose.val) =
      QuotientGroup.mk' (Subgroup.center S) (hf (g * h)).choose.val
    rw [map_mul, ← (hf g).choose_spec, ← (hf h).choose_spec, ← (hf (g * h)).choose_spec, map_mul])

theorem pullCharacter_eq (g : R) (t : adjointLifts Γ S)
    (ht : f g = QuotientGroup.mk' (Subgroup.center S) t.val) :
    d.pullCharacter hc f hf g = d.adjointCharacter hc t := by
  apply d.adjointCharacter_eq hc (hf g).choose t
  exact QuotientGroup.eq.mp (ht.symm.trans (hf g).choose_spec)

end LieOrbitFactor

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}
  {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type*} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  (C : LieMatchingChart T A d hc) {M : Type*} [AddCommGroup M] (B : LieAmbientRoots A M)

namespace LieMatchingChart

/-- The adjoint class of a fixed ambient point has a lift with central Galois defects. -/
theorem projectRoots_lift (p : LieLatticePoints (galoisMap F E K) K B.action)
    (hp : ∀ τ : K ≃ₐ[F] K, τ • p = p) :
    ∃ t : adjointLifts (K ≃ₐ[F] K) S,
      C.projectRoots B.action B.incl p = QuotientGroup.mk' (Subgroup.center S) t.val := by
  obtain ⟨a, ha⟩ := roots_surjective A K
    ((coords _ _ B.action p).comp B.incl.toAddMonoidHom.toMultiplicative)
  have hv (q : Q D) : coords _ _ A.pinned.weights a (ofAdd q.val) =
      coords _ _ B.action p (ofAdd (B.incl q)) := DFunLike.congr_fun ha (ofAdd q)
  have he (τ : K ≃ₐ[F] K) : roots A K (τ • a) = roots A K a := by
    apply MonoidHom.ext
    intro q
    change coords _ _ A.pinned.weights (τ • a) (ofAdd q.toAdd.val) =
      coords _ _ A.pinned.weights a (ofAdd q.toAdd.val)
    rw [coords_smul, hv, ← hp τ, coords_smul, B.equivariant]
    change τ • coords _ _ A.pinned.weights a
      (ofAdd ((A.pin ((galoisMap F E K τ)⁻¹)).weightMap q.toAdd.val)) = _
    rw [← A.pinRoots_val, hv]
  refine ⟨⟨C.pin a, ?_⟩, ?_⟩
  · intro τ
    apply QuotientGroup.eq.mp
    change QuotientGroup.mk' (Subgroup.center S) (C.pin a) =
      QuotientGroup.mk' (Subgroup.center S) (τ • C.pin a)
    rw [← C.equivariant, ← C.adjointTorus_roots, ← C.adjointTorus_roots, he]
  · exact (congrArg C.adjointTorus ha.symm).trans (C.adjointTorus_roots a)

end LieMatchingChart

namespace LieIntegralChart
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (O : LocalField.TopologicalData F E)
  {G : GroupScheme (Spec (CommRingCat.of F))} (H : LocalFieldIntegralModel F G)
  {N : Type u} [Finite N]
  (i : splitTorus (Spec (CommRingCat.of ↥O.Integers)) N ⟶ (lieModelExtension O H).group)
  (b : Module.Basis N ℤ M) (hi : IsClosedSubgroup i)
  (he : ∀ (τ : K ≃ₐ[F] K) q, incl O H i B.action b K (τ • q) =
    GaloisPoint.conjugate F K G τ (incl O H i B.action b K q))

/-- The character of integral torus points acting on the stable Lie orbit. -/
def character : integralTorus O H i B.action b K →* ℂˣ :=
  d.pullCharacter hc ((C.projectRoots B.action B.incl).comp (coordinates O H i B.action b K hi))
    (fun g => C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g))

theorem character_eq (g : integralTorus O H i B.action b K)
    (t : adjointLifts (K ≃ₐ[F] K) S)
    (ht : C.projectRoots B.action B.incl (coordinates O H i B.action b K hi g) =
      QuotientGroup.mk' (Subgroup.center S) t.val) :
    character C B O H i b hi he g = d.adjointCharacter hc t :=
  d.pullCharacter_eq hc _ _ g t ht

/-- Equivariance of the Lie factor under forward conjugation. -/
theorem factor_smul [MulAction (rationalPoints G) V]
    (act : ∀ (g : integralTorus O H i B.action b K) (t : S),
      C.projectRoots B.action B.incl (coordinates O H i B.action b K hi g) =
        QuotientGroup.mk' (Subgroup.center S) t → ∀ y : V, g.val • y = t • y)
    (g : integralTorus O H i B.action b K) (y : V) :
    d.factor (g.val • y) = (character C B O H i b hi he g : ℂ) * d.factor y := by
  obtain ⟨t, ht⟩ := C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g)
  rw [act g t.val ht, d.factor_adjoint hc t, character_eq C B O H i b hi he g t ht]

/-- Inverse conjugation in torus coordinates only needs the torus action on the Lie space. -/
theorem factor_inv_smul [MulAction (LieLatticePoints (galoisMap F E K) K B.action) V]
    (act : ∀ q (t : S), C.projectRoots B.action B.incl q =
      QuotientGroup.mk' (Subgroup.center S) t → ∀ y : V, q • y = t • y)
    (g : integralTorus O H i B.action b K) (y : V) :
    d.factor ((coordinates O H i B.action b K hi g)⁻¹ • y) =
      ((character C B O H i b hi he g)⁻¹ : ℂˣ) * d.factor y := by
  obtain ⟨t, ht⟩ := C.projectRoots_lift B _ (coordinates_fixed O H i B.action b hi he g⁻¹)
  rw [← map_inv, act _ t.val ht, d.factor_adjoint hc t, ← map_inv,
    character_eq C B O H i b hi he g⁻¹ t ht]

end LieIntegralChart
end Langlands.Endoscopy.Weighted
