import Langlands.Endoscopy.Weighted.LieLatticeEvaluation
import Langlands.Endoscopy.Weighted.LieLeviLift

/-! # The pinned adjoint torus and ambient lattice lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Nonstandard ConnectedCentreDatum StableOrbit Ramification.Local LieLatticePoints
open ClassFieldTheory.Local Multiplicative LieTorusTwist
open scoped _root_.CategoryTheory.MonObj

universe u i j

section
variable {D : BasedDatum.{i,j,j}} {Γ : Type*} [Group Γ] (A : LieTorusTwist D Γ)

namespace LieTorusTwist

/-- The pinned action on the root lattice, read off from the first
coordinate of the enlargement. -/
def pinRoots : Representation ℤ Γ (Q D) where
  toFun g := (LinearMap.fst ℤ (Q D) D.X).comp
    ((A.pinned.chars g).comp (LinearMap.inl ℤ (Q D) D.X))
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro q
    have hp : A.pinned.chars h (q, 0) = ((A.pinned.chars h (q, 0)).1, 0) := by
      refine Prod.ext rfl ?_
      exact map_zero (A.pin h).weightMap
    change (A.pinned.chars (g * h) (q, 0)).1 = _
    rw [map_mul, Module.End.mul_apply, hp]
    rfl

theorem pinRoots_chars (g : Γ) (q : Q D) :
    A.pinned.chars g (q, 0) = (A.pinRoots g q, 0) := by
  refine Prod.ext rfl ?_
  exact map_zero (A.pin g).weightMap

theorem pinRoots_val (g : Γ) (q : Q D) :
    (A.pinRoots g q).val = (A.pin g).weightMap q.val := by
  have h := A.pinned.restrict_charMap g (q, 0)
  change restrict D (A.pinned.chars g (q, 0)) = (A.pin g).weightMap (restrict D (q, 0)) at h
  rw [pinRoots_chars] at h
  change (A.pinRoots g q).val + 0 = (A.pin g).weightMap (q.val + 0) at h
  simpa only [add_zero] using h

theorem pinRoots_fixed {g : Γ} (h : A.pin g = 1) (q : Q D) : A.pinRoots g q = q := by
  apply Subtype.ext
  rw [pinRoots_val, h]
  rfl

end LieTorusTwist

/-- An inclusion of adjoint characters allowing lifts on cocharacters.
Only the inclusion has to commute with the Galois action. -/
structure LieAmbientRoots (M : Type*) [AddCommGroup M] where
  action : Representation ℤ Γ M
  incl : Q D →ₗ[ℤ] M
  equivariant : ∀ g q, action g (incl q) = incl (A.pinRoots g q)
  lift : Function.Surjective incl.dualMap

/-- A standard Levi inclusion has the required lifting property by extension
by zero on the complementary simple roots. -/
def LieAmbientRoots.standard (G : BasedDatum) (e : D.base.support ↪ G.base.support)
    (ρ : Representation ℤ Γ (Q G))
    (h : ∀ g i, ρ g (G.base.toWeightBasisInt (e i)) =
      lieLeviRoots D G e (A.pinRoots g (D.base.toWeightBasisInt i))) : LieAmbientRoots A (Q G) where
  action := ρ
  incl := lieLeviRoots D G e
  equivariant g := by
    have he : (ρ g).comp (lieLeviRoots D G e) = (lieLeviRoots D G e).comp (A.pinRoots g) := by
      apply D.base.toWeightBasisInt.ext
      intro i
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      conv_lhs => rw [lieLeviRoots, Module.Basis.constr_basis]
      exact h g i
    exact DFunLike.congr_fun he
  lift b := by
    refine ⟨(lieLeviProjection D G e).dualMap b, ?_⟩
    apply LinearMap.ext
    intro q
    exact congrArg b (lieLeviProjection_roots D G e q)

end

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {D : BasedDatum.{i,j,j}} {A : LieTorusTwist D (E ≃ₐ[F] E)}
  {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type*} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  (C : LieMatchingChart T A d hc)

namespace LieMatchingChart

/-- Restriction of pinned points to the root lattice. -/
def roots (A : LieTorusTwist D (E ≃ₐ[F] E)) (K : Type u) [Field K] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] :
    LieLatticePoints (galoisMap F E K) K A.pinned.weights →* (Multiplicative (Q D) →* Kˣ) where
  toFun a := (coords (galoisMap F E K) K A.pinned.weights a).comp
    (Q D).subtype.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

variable [IsAlgClosed K]

theorem roots_surjective (A : LieTorusTwist D (E ≃ₐ[F] E)) (K : Type u) [Field K]
    [Algebra F K] [Algebra E K] [IsScalarTower F E K] [IsAlgClosed K] :
    Function.Surjective (roots A K) := by
  intro f
  let i := (Q D).subtype.toAddMonoidHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  obtain ⟨ψ, hψ⟩ := ((Ngo.Local.imageDual i).2.2 K f).mp (by
    intro x hx
    rw [(map_eq_zero_iff i hi).mp hx, ofAdd_zero, map_one])
  exact ⟨(coords _ _ _).symm ψ, hψ⟩

omit [IsAlgClosed K] in
private theorem roots_ker : (roots A K).ker ≤
    ((QuotientGroup.mk' (Subgroup.center S)).comp C.pin).ker := by
  intro a ha
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact (C.agree a (fun q => DFunLike.congr_fun (MonoidHom.mem_ker.mp ha) (ofAdd q))).choose

/-- The adjoint class of a pinned lift of the given root values. -/
def adjointTorus : (Multiplicative (Q D) →* Kˣ) →* S ⧸ Subgroup.center S :=
  (roots A K).liftOfSurjective (roots_surjective A K)
    ⟨(QuotientGroup.mk' (Subgroup.center S)).comp C.pin, C.roots_ker⟩

theorem adjointTorus_roots (a : LieLatticePoints (galoisMap F E K) K A.pinned.weights) :
    C.adjointTorus (roots A K a) = QuotientGroup.mk' (Subgroup.center S) (C.pin a) := by
  let f := (roots A K).liftOfSurjective (G₃ := S ⧸ Subgroup.center S) (roots_surjective A K)
  exact DFunLike.congr_fun (congrArg Subtype.val (f.symm_apply_apply
    ⟨(QuotientGroup.mk' (Subgroup.center S)).comp C.pin, C.roots_ker⟩)) a

variable {M : Type*} [AddCommGroup M] (B : LieAmbientRoots A M)

/-- Restrict to the root lattice and take the corresponding adjoint class. -/
def projectRoots {N : Type*} [AddCommGroup N] (ρ : Representation ℤ (E ≃ₐ[F] E) N)
    (f : Q D →ₗ[ℤ] N) :
    LieLatticePoints (galoisMap F E K) K ρ →* S ⧸ Subgroup.center S where
  toFun p := C.adjointTorus ((coords _ _ ρ p).comp f.toAddMonoidHom.toMultiplicative)
  map_one' := map_one C.adjointTorus
  map_mul' p t := map_mul C.adjointTorus
    ((coords _ _ ρ p).comp f.toAddMonoidHom.toMultiplicative)
    ((coords _ _ ρ t).comp f.toAddMonoidHom.toMultiplicative)

private theorem lift_eval (b : Y D) (m : Module.Dual ℤ M) (hm : B.incl.dualMap m = lieAdjointCochar D b)
    (z : unitsRepresentation F E) (g : E ≃ₐ[F] E) :
    C.projectRoots B.action B.incl (evaluate B.action K z (B.action.dual g m)).toMul =
    C.projectRoots A.pinned.chars (LinearMap.inl ℤ (Q D) D.X)
      (evaluate A.pinned.chars K z (A.pinned.cochars g b)).toMul := by
  apply congrArg C.adjointTorus
  apply MonoidHom.ext
  intro q
  change coords (galoisMap F E K) K B.action
      (evaluate B.action K z (B.action.dual g m)).toMul (ofAdd (B.incl q.toAdd)) =
    coords (galoisMap F E K) K A.pinned.chars
      (evaluate A.pinned.chars K z (A.pinned.cochars g b)).toMul (ofAdd (q.toAdd, 0))
  rw [coords_evaluate, coords_evaluate]
  apply congrArg (fun n : ℤ =>
    (Units.map (algebraMap E K).toMonoidHom (Additive.toMul (show Additive Eˣ from z))) ^ n)
  change m (B.action g⁻¹ (B.incl q.toAdd)) = b (A.pinned.chars g⁻¹ (q.toAdd, 0))
  rw [B.equivariant, A.pinRoots_chars]
  exact DFunLike.congr_fun hm _

variable [ValuativeRel F] [TopologicalSpace F] (O : LocalField.TopologicalData F E)
  (hpin : ∀ g : inertia O F, A.pin g.val = 1)
  (hu : ∀ (g : inertia O F) m, B.action g.val m = m)

/-- The two projections to the adjoint group and the lifted evaluations
from a matching chart and an unramified ambient root inclusion. -/
def ambient : LieAmbientPinning O T D C.tori (C.inertiaData O hpin)
    (Module.Dual ℤ M) (LieLatticePoints (galoisMap F E K) K B.action) (S ⧸ Subgroup.center S) where
  adjoint := QuotientGroup.mk' (Subgroup.center S)
  kernel := QuotientGroup.ker_mk' _
  pinned := C.projectRoots A.pinned.chars (LinearMap.inl ℤ (Q D) D.X)
  restrict a := by
    refine Eq.trans ?_ (C.adjointTorus_roots a)
    apply congrArg C.adjointTorus
    apply MonoidHom.ext
    intro q
    change coords (galoisMap F E K) K A.pinned.chars
        (A.pinned.incl _ K a) (ofAdd (q.toAdd, 0)) =
      coords (galoisMap F E K) K A.pinned.weights a (ofAdd q.toAdd.val)
    rw [incl_coords]
    change coords (galoisMap F E K) K A.pinned.weights a (ofAdd (q.toAdd.val + 0)) = _
    rw [add_zero]
  kill z := by
    refine Eq.trans (congrArg C.adjointTorus ?_) (map_one C.adjointTorus)
    apply MonoidHom.ext
    intro q
    exact map_one (coords (galoisMap F E K) K A.pinned.weights z)
  project := C.projectRoots B.action B.incl
  action := B.action.dual
  unramified g b := by
    apply LinearMap.ext
    intro m
    exact congrArg b (hu g⁻¹ m)
  eval := evaluate B.action K
  equivariant := evaluate_smul B.action
  lifts b := by
    obtain ⟨m, hm⟩ := B.lift (lieAdjointCochar D b)
    exact ⟨m, C.lift_eval B b m hm⟩

end LieMatchingChart
end Langlands.Endoscopy.Weighted
