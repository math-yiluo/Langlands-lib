import Langlands.Endoscopy.Transfer.AuxiliaryDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.StableDiscriminant
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjection
import Langlands.GroupScheme.Rational.TangentImageBaseChange
import Langlands.Stabilization.Conventions.ArchOrbitalProof
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Discriminants under projection from the auxiliary group -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme SimultaneousTransfer
open Langlands.Stabilization.Conventions.ArchOrbital

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192

namespace AuxiliaryDiscriminant

/-- A surjection intertwining the two operators and reflecting fixed vectors
induces a conjugacy on the moving quotients. -/
private theorem quotient_det {F V W : Type u} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (a : Module.End F V) (b : Module.End F W) (s : V →ₗ[F] W)
    (hs : Function.Surjective s) (hc : ∀ x, s (a x) = b (s x))
    (hr : ∀ x, (LinearMap.id - b : Module.End F W) (s x) = 0 →
      (LinearMap.id - a : Module.End F V) x = 0) :
    movingDet b = movingDet a := by
  let f := LinearMap.id - a
  let g := LinearMap.id - b
  let P := LinearMap.ker f
  let Q := LinearMap.ker g
  have h (x : V) : s (f x) = g (s x) := by
    change s (x - a x) = s x - b (s x)
    rw [map_sub, hc]
  let t := P.mapQ Q s (by
    intro x hx
    exact LinearMap.mem_ker.mpr ((h x).symm.trans (by rw [LinearMap.mem_ker.mp hx, map_zero])))
  have hinj : Function.Injective t := by
    apply (injective_iff_map_eq_zero t).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := P.mkQ_surjective y
    change Submodule.Quotient.mk (s x) = (0 : W ⧸ Q) at hy
    change Submodule.Quotient.mk x = (0 : V ⧸ P)
    rw [Submodule.Quotient.mk_eq_zero] at hy ⊢
    exact LinearMap.mem_ker.mpr (hr x (LinearMap.mem_ker.mp hy))
  have hsurj : Function.Surjective t := by
    intro z
    obtain ⟨y, rfl⟩ := Q.mkQ_surjective z
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨P.mkQ x, rfl⟩
  let e := LinearEquiv.ofBijective t ⟨hinj, hsurj⟩
  unfold movingDet
  dsimp only
  rw [← LinearMap.det_conj _ e]
  congr 1
  apply LinearMap.ext
  intro w
  obtain ⟨y, rfl⟩ := e.surjective w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  obtain ⟨x, rfl⟩ := P.mkQ_surjective y
  exact congrArg Q.mkQ (h x).symm

section Projection
variable {F : Type u} [Field F] [CharZero F]
    {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [IsAffineHom J.X.hom]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ)

/-- Projection from the auxiliary group preserves the moving determinant at a
regular point: the differential of the projection is surjective and reflects
fixed vectors, since the central kernel contributes only fixed directions. -/
theorem project (p : Regular φ) :
    movingDet (adjointDifferential θ (E.project p.val)) =
      movingDet (adjointDifferential φ p.val) := by
  have hJ := E.upstairs.isConnectedReductive
  have : Smooth J.X.hom := hJ.smooth
  have : Smooth H.X.hom := E.downstairs.isConnectedReductive.smooth
  have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsClosedImmersion E.i.hom.hom.left := E.closed
  have : Mono E.i.hom.hom := Over.mono_of_mono_left _
  have hπ : Smooth E.π.hom.hom.left :=
    E.quotient.smooth_of_smooth_kernel ⟨inferInstance, rfl⟩ E.induced.isTorus.smooth
  have hc (x : Additive (lieKernel J F)) :
      Lie.targetMapLinear E.π F (adjointDifferential φ p.val x) =
        adjointDifferential θ (E.project p.val) (Lie.targetMapLinear E.π F x) := by
    rw [adjointDifferential, adjointDifferential, ← targetMapLinear_comp_apply,
      E.adjointAt_hom_comp_π, targetMapLinear_comp_apply]
  apply quotient_det _ _ _ (Lie.targetMapLinear_surjective_of_smooth E.π F hπ) hc
  intro x hx
  have hk : (LinearMap.id - adjointDifferential φ p.val : Module.End F (Additive (lieKernel J F))) x ∈
      LinearMap.ker (Lie.targetMapLinear E.π F) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hc]
    exact hx
  rw [← lie_range_kernelι_eq_ker_targetMapLinear, E.quotient.2.2.2,
    SubgroupFunctor.lie_eq_range _ _ E.i ⟨inferInstance, rfl⟩] at hk
  obtain ⟨c, he⟩ := hk
  apply p.property.some.semisimple.ker_displacement hJ E.innerUp.finiteGeometricOuterOrder
  rw [← he, LinearMap.sub_apply, LinearMap.id_apply, adjointDifferential,
    ← targetMapLinear_comp_apply, E.i_comp_adjointAt_hom, sub_self]

end Projection

section Geometry

private theorem polynomial_of_lift {F K V W : Type u} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module K W]
    (a b : Module.End F V) (c d : Module.End K W)
    (e : K ⊗[F] V ≃ₗ[K] W) (u : W ≃ₗ[K] W)
    (ha : ∀ x, c (e (1 ⊗ₜ[F] x)) = e (1 ⊗ₜ[F] a x))
    (hb : ∀ x, d (e (1 ⊗ₜ[F] x)) = e (1 ⊗ₜ[F] b x))
    (hc : ∀ w, u (c w) = d (u w)) :
    (a - 1).charpoly = (b - 1).charpoly := by
  have intertwine (f : Module.End F V) (g : Module.End K W)
      (h : ∀ x, g (e (1 ⊗ₜ[F] x)) = e (1 ⊗ₜ[F] f x)) (v : K ⊗[F] V) :
      e ((f - 1).baseChange K v) = (g - 1) (e v) := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul k x =>
      rw [show k ⊗ₜ[F] x = k • ((1 : K) ⊗ₜ[F] x) by rw [TensorProduct.smul_tmul', smul_eq_mul,
        mul_one]]
      rw [map_smul, map_smul, map_smul, map_smul, LinearMap.baseChange_tmul,
        LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
        TensorProduct.tmul_sub, map_sub, h]
  let t := (e.trans u).trans e.symm
  apply Polynomial.map_injective _ (algebraMap F K).injective
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange, ← t.charpoly_conj]
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := t.surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  apply e.injective
  rw [intertwine b d hb]
  simp only [t, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, intertwine a c ha,
    LinearMap.sub_apply, Module.End.one_apply, map_sub, hc]

variable {F : Type u} [Field F] {J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom J.X.hom] [LocallyOfFiniteType J.X.hom] {φ : J ≅ J}

local notation "Ω" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

local instance : IsAffineHom ((bc).obj J).X.hom := by
  change IsAffineHom (pullback.snd J.X.hom (toAlgebraicClosure F))
  infer_instance

private theorem differential_map (φ : J ≅ J) (p : rationalPoints J)
    (x : Additive (lieKernel J F)) :
    adjointDifferential ((bc).mapIso φ) (baseChangeBasePoint (toAlgebraicClosure F) J p)
        (Lie.schemeScalarExtension (K := Ω) J (1 ⊗ₜ[F] x)) =
      Lie.schemeScalarExtension (K := Ω) J (1 ⊗ₜ[F] adjointDifferential φ p x) := by
  have he : (adjointAt ((bc).mapIso φ) (baseChangeBasePoint (toAlgebraicClosure F) J p)).hom =
      (bc).map (adjointAt φ p).hom := by
    rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Functor.map_comp,
      baseChange_innerIso_hom]
    rfl
  unfold adjointDifferential
  rw [he]
  exact Lie.targetMapLinear_schemeScalarExtension_one_tmul (K := Ω) (adjointAt φ p).hom x

private theorem geometric_polynomial {p q : rationalPoints J} (h : geometricConjugate φ p q) :
    (adjointDifferential φ q - 1).charpoly = (adjointDifferential φ p - 1).charpoly := by
  obtain ⟨x, hx⟩ := h
  refine polynomial_of_lift _ _ _ _ (Lie.schemeScalarExtension (K := Ω) J)
    (Lie.targetEquiv (((bc).obj J).innerIso x) Ω)
    (differential_map φ q) (differential_map φ p) ?_
  intro v
  rw [← hx]
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
    Category.assoc, ← Grp.comp_hom_hom, adjointAt_conj]

/-- Geometrically twisted-conjugate regular points have equal moving
determinants. -/
theorem stable [CharZero F] (hJ : IsConnectedReductive J) (hφ : GeometricallyInner φ)
    {p q : Regular φ} (h : geometricConjugate φ p.val q.val) :
    movingDet (adjointDifferential φ q.val) = movingDet (adjointDifferential φ p.val) := by
  have hd (r : Regular φ) :=
    r.property.some.semisimple.movingDet_ne_zero hJ hφ.finiteGeometricOuterOrder
  rw [← trailing_moving _ (hd q), ← trailing_moving _ (hd p), geometric_polynomial h]

end Geometry

private theorem sqrt_abs {F : Type u} [RCLike F] (x : F) :
    Real.sqrt (Archimedean.absF x) =
      Real.sqrt (NormedField.toAbsoluteValue F x) ^ Module.finrank ℝ F := by
  change Real.sqrt (‖x‖ ^ Module.finrank ℝ F) = Real.sqrt ‖x‖ ^ Module.finrank ℝ F
  generalize Module.finrank ℝ F = n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg (norm_nonneg x) _), ih]

end AuxiliaryDiscriminant

open AuxiliaryDiscriminant

theorem auxiliaryDiscriminant : AuxiliaryDiscriminantStatement.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro F _ _ H J _ _ _ _ θ φ E p q h
    exact (project E q).trans (stable E.upstairs.isConnectedReductive E.innerUp h)
  · intro F _ G H J _ _ _ _ _ α θ φ N E T δ q hq
    rw [project E, stable E.upstairs.isConnectedReductive E.innerUp ((T δ.val).stable q hq)]
    rfl
  · intro h F K _ _ _ G G₀ H J _ _ _ _ _ _ _ φ N E δ p T TH i j f γH P Q
    have hα : GeometricallyInner (Iso.refl G) := by
      refine ⟨1, ?_⟩
      apply Iso.ext
      simp [innerIso_one_hom]
    have hd : Archimedean.absF N.det = 1 := by simp [inner_det N hα, Archimedean.absF]
    have hδ := (auxiliaryProjection H J _ φ E δ).some.semisimple
    rw [Archimedean.sourceRoot, hd, div_one, Archimedean.targetRoot, ← project E δ,
      sqrt_abs, sqrt_abs, ((h F K).1 p.val p.property.some.semisimple _ _ P).2,
      ((h F K).1 _ hδ _ _ Q).2, TransferFactor.deltaIVOf, div_pow]

end Langlands.Endoscopy.Transfer
