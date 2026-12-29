import Langlands.Endoscopy.Weighted.FrameLeviCover
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Stable Lie classes under central translation from the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.FrameLeviCover
open GroupScheme RationalLie DiagramLeviCoverProof DiagramLieCoverClass

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (B : FrameLeviCover i)

/-- A rational lift after removal of the ambient central term. -/
structure Shift (x : Space H) where
  z : Space H
  w : Space B.P
  central : Lie.elementCentralizer G (Lie.targetMapLinear i F z).toMul = ⊤
  image : Lie.targetMapLinear B.f F w + z = x

theorem exists_shift (x : Space H) : Nonempty (B.Shift x) := by
  obtain ⟨z, w, hz, he⟩ := B.split_vector x
  exact ⟨⟨z, w, hz, he⟩⟩

omit [CharZero F] in
theorem lift_action {K : Type} [Field K] [Algebra F K] [IsAlgClosed K] (g : Lie.AffinePoints H K) :
    ∃ a : Lie.AffinePoints B.P K, ∀ v, adjoint H K g (Lie.targetMapLinear B.f K v) =
      Lie.targetMapLinear B.f K (adjoint B.P K a v) := by
  have := B.square.mono
  obtain ⟨a, c, hc, rfl⟩ := exists_lift B.cover B.levi B.square.commutes B.square.represents.2 g
  refine ⟨a, fun v => ?_⟩
  rw [map_mul, Module.End.mul_apply, adjoint_eq_self_of_central i c hc, adjoint_target]

namespace Shift
variable {B} {x : Space H} (S : B.Shift x)

def shift (u : Space B.P) : Space H := Lie.targetMapLinear B.f F u + S.z

omit [CharZero F] in
theorem shift_w : S.shift S.w = x := S.image

theorem injective : Function.Injective S.shift :=
  fun _ _ h => B.injective F (add_right_cancel h)

omit [CharZero F] in
theorem fixed {K : Type} [Field K] [Algebra F K] (g : Lie.AffinePoints H K) :
    adjoint H K g (lieKernelMapLinear H (Algebra.ofId F K) S.z) =
      lieKernelMapLinear H (Algebra.ofId F K) S.z := by
  have := B.square.mono
  apply Lie.targetMapLinear_injective i K
  rw [← adjoint_target, ← lieKernelMapLinear_targetMapLinear]
  apply (Lie.mem_elementCentralizer_adjoint_iff G (Lie.targetMapLinear i F S.z).toMul _).mp
  rw [S.central]
  exact Subgroup.mem_top _

omit [CharZero F] in
theorem fixed_rational (g : rationalPoints H) : g • S.z = S.z := by
  have h := S.fixed (AffineWeil.sectionsCoeffEquiv F H g)
  have he : lieKernelMapLinear H (Algebra.ofId F F) S.z = S.z :=
    congrArg Additive.ofMul (lieKernelMap_id H S.z.toMul)
  rw [he] at h
  exact h

variable (K : Type) [Field K] [Algebra F K] [IsAlgClosure F K]
  [LocallyOfFiniteType H.X.hom]

/-- All geometric conjugates lift after subtracting the same central
term. The lifted vector descends by injectivity on geometric tangents. -/
theorem stable : Set.BijOn S.shift {u | LieConjugateOver K S.w u}
    {v | LieConjugateOver K x v} := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  refine ⟨?_, S.injective.injOn, ?_⟩
  · rintro u ⟨a, ha⟩
    refine ⟨a ≫ B.f.hom.hom, ?_⟩
    conv_lhs => rw [← S.image]
    rw [shift, map_add, map_add, map_add, lieKernelMapLinear_targetMapLinear,
      lieKernelMapLinear_targetMapLinear, adjoint_target, ha, S.fixed]
  · rintro v ⟨g, hg⟩
    obtain ⟨a, ha⟩ := B.lift_action g
    let U := adjoint B.P K a (lieKernelMapLinear B.P (Algebra.ofId F K) S.w)
    have hu : Lie.targetMapLinear B.f K U = lieKernelMapLinear H (Algebra.ofId F K) (v - S.z) := by
      rw [← S.image, map_add, map_add, lieKernelMapLinear_targetMapLinear, S.fixed, ha] at hg
      rw [map_sub]
      exact eq_sub_of_add_eq hg
    have hfix (σ : K ≃ₐ[F] K) : lieKernelMapLinear B.P σ.toAlgHom U = U := by
      apply B.injective K
      rw [← lieKernelMapLinear_targetMapLinear, hu, Lie.lieKernelMapLinear_base_fixed]
    obtain ⟨u, he⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K B.P ⟨U, hfix⟩
    have he' : lieKernelMapLinear B.P (Algebra.ofId F K) u = U := he
    refine ⟨u, ⟨a, he'.symm⟩, ?_⟩
    apply Lie.lieKernelMapLinear_base_injective F K H
    rw [shift, map_add, lieKernelMapLinear_targetMapLinear, he', hu, map_sub, sub_add_cancel]

end Shift

variable [LocallyOfFiniteType H.X.hom]
/-- The action of the ordinary rational Levi on the covering Lie algebra
is determined by the injective differential. -/
theorem exists_action : ∃! ρ : Lie.AffinePoints H F →* Module.End F (Space B.P),
    ∀ g u, Lie.targetMapLinear B.f F (ρ g u) = adjoint H F g (Lie.targetMapLinear B.f F u) := by
  let K := AlgebraicClosure F
  apply existsUnique_action _ (B.injective F) _
  apply stable_rational (B.injective K)
  intro g u
  obtain ⟨a, ha⟩ := B.lift_action g
  exact ⟨_, (ha u).symm⟩

@[instance_reducible] def action : MulAction (rationalPoints H) (Space B.P) :=
  let ψ := B.exists_action.choose.comp (AffineWeil.sectionsCoeffEquiv F H).toMonoidHom
  { smul := fun g u => ψ g u
    one_smul := by
      intro u
      change ψ 1 u = u
      rw [map_one, Module.End.one_apply]
    mul_smul := by
      intro g h u
      change ψ (g * h) u = ψ g (ψ h u)
      rw [map_mul, Module.End.mul_apply] }

theorem action_spec (g : rationalPoints H) (u : Space B.P) : letI := B.action
    Lie.targetMapLinear B.f F (g • u) = g • Lie.targetMapLinear B.f F u :=
  B.exists_action.choose_spec.1 (AffineWeil.sectionsCoeffEquiv F H g) u

theorem action_cover (s : rationalPoints B.P) (u : Space B.P) : letI := B.action
    rationalPoints.map B.f s • u = s • u := by
  let _ := B.action
  apply B.injective F
  rw [B.action_spec, GeometricLie.target_smul]

theorem Shift.equivariant {B : FrameLeviCover i} {x : Space H} (S : B.Shift x)
    (g : rationalPoints H) (u : Space B.P) : letI := B.action
    S.shift (g • u) = g • S.shift u := by
  let _ := B.action
  unfold shift
  rw [B.action_spec]
  change _ = adjoint H F (AffineWeil.sectionsCoeffEquiv F H g) (_ + _)
  rw [map_add]
  exact congrArg (_ + ·) (S.fixed_rational g).symm

end Langlands.Endoscopy.Weighted.FrameLeviCover
