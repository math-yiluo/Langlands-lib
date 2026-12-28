import Langlands.Endoscopy.Weighted.DiagramFrameRebase
import Langlands.Endoscopy.Weighted.DiagramSurvivingFamily

/-! # Transport of the rational Lie classes between integral twists -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

section Transport
variable {G : Type} [Group G]

/-- A change of twist by an inner conjugation defined over the base
field, differing from the relative transporter by a neutral correction. -/
structure DiagramClassTransport (Γ : Type) [Group Γ] [MulDistribMulAction Γ G]
    (N : Subgroup G) (y z : G) where
  g : G
  neutral : z⁻¹ * g * y ∈ N
  central : ∀ σ : Γ, (σ • g)⁻¹ * g ∈ Subgroup.center G

namespace DiagramClassTransport
variable {Γ : Type} [Group Γ] [MulDistribMulAction Γ G]
  {N : Subgroup G} {y z : G} (C : DiagramClassTransport Γ N y z)
  {R : Type} [Group R] {j : R →* G}
  {V : Type} [MulAction G V] [MulAction Γ V]

private theorem conjugate_smul (σ : Γ) (a : G) :
    σ • (MulAut.conj C.g a) = MulAut.conj C.g (σ • a) := by
  rw [MulAut.conj_apply, MulAut.conj_apply, smul_mul', smul_mul', smul_inv']
  have h := Subgroup.mem_center_iff.mp (C.central σ) (σ • a)
  calc
    _ = (σ • C.g) * ((σ • a) * ((σ • C.g)⁻¹ * C.g)) * C.g⁻¹ := by group
    _ = _ := by rw [h]; group

/-- Conjugation is a bijection on the rational neutral groups. -/
theorem group_iff (hj : j.range = fixedGroup Γ G) (a : G) :
    MulAut.conj C.g a ∈ rationalConjugate j N z ↔ a ∈ rationalConjugate j N y := by
  rw [mem_rationalConjugate_iff, mem_rationalConjugate_iff, hj]
  apply and_congr
  · exact forall_congr' fun σ => by
      rw [C.conjugate_smul, (MulAut.conj C.g).injective.eq_iff]
  · let n := z⁻¹ * C.g * y
    have hn : n ∈ N := C.neutral
    rw [show z⁻¹ * MulAut.conj C.g a * z = n * (y⁻¹ * a * y) * n⁻¹ by
      rw [MulAut.conj_apply]; dsimp [n]; group]
    refine ⟨fun h => ?_, fun h => N.mul_mem (N.mul_mem hn h) (N.inv_mem hn)⟩
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using
      N.mul_mem (N.inv_mem hn) (N.mul_mem h hn)

variable (hact : ∀ (σ : Γ) (g : G) (v : V), σ • (g • v) = (σ • g) • (σ • v))
  (hc : ∀ c ∈ Subgroup.center G, ∀ v : V, c • v = v)

include hact hc in
/-- The same transporter carries the entire transported class, including
its rationality condition. -/
theorem class_iff (u v : V) :
    C.g • v ∈ transportedClass Γ (lieOrbit N u) z ↔ v ∈ transportedClass Γ (lieOrbit N u) y := by
  apply and_congr
  · apply forall_congr'
    intro σ
    have he : (σ • C.g) • (σ • v) = C.g • (σ • v) := by
      calc
        _ = (σ • C.g) • (((σ • C.g)⁻¹ * C.g) • (σ • v)) := by rw [hc _ (C.central σ)]
        _ = _ := by rw [← mul_smul, mul_inv_cancel_left]
    rw [hact, he, (MulAction.injective C.g).eq_iff]
  · constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨_, N.mul_mem (N.inv_mem C.neutral) ha, ?_⟩
      rw [mul_smul, h, ← mul_smul, ← mul_smul]
      congr 1
      group
    · rintro ⟨a, ha, h⟩
      refine ⟨_, N.mul_mem C.neutral ha, ?_⟩
      rw [mul_smul, h, ← mul_smul, ← mul_smul, mul_assoc, mul_inv_cancel]
      simp

include hact hc in
/-- Transport one complete system of representatives with its original
index type. The assertion also applies when the source is empty. -/
theorem carry (hj : j.range = fixedGroup Γ G) {u : V} {Y : Type} {t : Y → G} {S : Y → Set V}
    (hs : RepresentsTwistedLieClasses Γ j N u t S) (i : Y) (hy : t i = y) :
    let f := fun x : S i => C.g • x.val
    let W := transportedClass Γ (lieOrbit N u) z
    let H := rationalConjugate j N z
    Function.Injective f ∧ Set.range f ⊆ W ∧ (∀ v ∈ W, ∃ k, ∃ a ∈ H, a • f k = v) ∧
      (∀ k k', ∀ a ∈ H, a • f k = f k' → k = k') := by
  subst y
  have he (a : G) (v : V) : MulAut.conj C.g a • (C.g • v) = C.g • (a • v) := by
    rw [MulAut.conj_apply, mul_smul, inv_smul_smul, mul_smul]
  refine ⟨fun _ _ h => Subtype.ext (MulAction.injective C.g h), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (C.class_iff hact hc _ _).mpr (hs.1 _ x.property)
  · intro v hv
    obtain ⟨w, rfl⟩ := MulAction.surjective C.g v
    obtain ⟨x, hx, a, ha, h⟩ := hs.2.1 i w ((C.class_iff hact hc _ _).mp hv)
    exact ⟨⟨x, hx⟩, _, (C.group_iff hj a).mpr ha, (he a x).trans (congrArg (C.g • ·) h)⟩
  · intro k k' b hb heq
    obtain ⟨a, rfl⟩ := (MulAut.conj C.g).surjective b
    exact Subtype.ext (hs.2.2 i _ k.property _ k'.property a ((C.group_iff hj a).mp hb)
      (MulAction.injective C.g ((he a k.val).symm.trans heq)))

end DiagramClassTransport
end Transport

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type v} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {y z : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- The correction of the relative integral comparison supplies both
transport identities for the original neutral group. -/
def HyperspecialTwistData.Rebase.transport {T : HyperspecialTwistData M B} (R : T.Rebase y)
    (W : DiagramIntegralTwist R.twist (z * y⁻¹)) : DiagramClassTransport Γ T.N y z where
  g := z * y⁻¹ * W.d
  neutral := by
    have h := W.neutral
    rw [R.neutral, geometricTwist_mem_map_conj_iff] at h
    rwa [← mul_assoc z⁻¹, ← mul_assoc z⁻¹, inv_mul_cancel, one_mul]
  central σ := (W.central σ).1

end Langlands.Endoscopy.Weighted
