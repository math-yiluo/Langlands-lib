import Langlands.Endoscopy.Weighted.ShiftedAbelianLift

/-! # A rational commutator above stable conjugation of a shifted torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality LieOrbitFactor

private theorem commutator_mul_central {H : Type*} [Group H] (a b z : H)
    (hz : z ∈ Subgroup.center H) :
    a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  rw [← mul_assoc a b z, mul_assoc (a * b) z a⁻¹, (Subgroup.mem_center_iff.mp hz a⁻¹).symm]
  group

section
variable {Γ S R Y A V H : Type*} [Group Γ] [TopologicalSpace Γ] [Group R]
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y]
  {x : MulAction.fixedPoints Γ Y} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup V]
  [Group H] [MulDistribMulAction Γ H]

namespace LieOrbitFactor
variable (d : LieOrbitFactor S x A)

/-- A stable transporter commutes modulo rational points with a rational
adjoint lift in the stabilizer torus. -/
def stableCommutator (g : Transporter S x) (t : adjointLifts Γ S)
    (ht : t.val ∈ isotropy S x) : fixedGroup Γ S := by
  refine ⟨g.val * t.val * g.val⁻¹ * t.val⁻¹, fun σ => ?_⟩
  let b := (transporterCocycle S x g).val σ
  have he : Commute b (⟨t.val, ht⟩ : isotropy S x) :=
    d.e.injective (by rw [map_mul, map_mul, mul_comm])
  have hm : g.val⁻¹ * (σ • g.val) * t.val = t.val * (g.val⁻¹ * (σ • g.val)) :=
    congrArg Subtype.val he.eq
  have hc : (σ • g.val) * t.val * (σ • g.val)⁻¹ = g.val * t.val * g.val⁻¹ := by
    calc
      _ = g.val * (g.val⁻¹ * (σ • g.val) * t.val) * (σ • g.val)⁻¹ := by group
      _ = _ := by rw [hm]; group
  have hz := commutator_mul_central (σ • g.val) t.val _ (t.property σ)
  rw [mul_inv_cancel_left, hc] at hz
  simp only [smul_mul', smul_inv']
  exact hz

end LieOrbitFactor

namespace AbelianLift
variable {d : LieOrbitFactor S x A} {l : RationalLifts Γ S R} {E : TorusComplex Γ A V}
  (M : AbelianLift d l E H)

theorem stableCommutator_image (g : Transporter S x) (t : R)
    (ht : (l.lift t).val ∈ isotropy S x) :
    M.sc (d.stableCommutator g (l.lift t) ht).val =
      M.sc g.val * M.rat t * (M.sc g.val)⁻¹ * (M.rat t)⁻¹ := by
  rw [M.split, commutator_mul_central _ _ _ (M.central t)]
  change M.sc (g.val * (l.lift t).val * g.val⁻¹ * (l.lift t).val⁻¹) = _
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]

end AbelianLift
end

namespace ShiftedClass
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard CentralProjection GeometricLie RationalLie GaloisPointComparison
open LeviCoverIndexProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} (B : ShiftedClass p X)
  {A : Type} [CommGroup A] [MulDistribMulAction (K ≃ₐ[F] K) A]
  (d : LieOrbitFactor (Points K p.group) (extend K p.group X) A)

theorem lift_mem_isotropy (t : rationalPoints B.n.group) (ht : pointExtend F K B.n.group t ∈ B.lower d) :
    (B.decomposition.lifts.lift t).val ∈ isotropy (Points K p.group) (extend K p.group X) := by
  apply (B.mem_stabilizer_iff _).mp
  have hz : B.decomposition.z t ∈ B.lower d := (B.centralComponent d t).property
  have h := (B.lower d).mul_mem ((B.lower d).inv_mem hz) ht
  rw [B.decomposition.split, inv_mul_cancel_left] at h
  exact h

/-- The difference between a rational element of the torus and its
stable translate belongs to the image of the rational covering Levi. -/
theorem stable_lift [IsAffine p.group.X.left]
    (g : Transporter (Points K p.group) (extend K p.group X)) (t : rationalPoints B.n.group)
    (ht : pointExtend F K B.n.group t ∈ B.lower d) :
    ∃ c : rationalPoints p.group, pointExtend F K B.n.group (rationalPoints.map B.D.f c * t) =
      B.coverMap g.val * pointExtend F K B.n.group t * (B.coverMap g.val)⁻¹ := by
  have hm := B.lift_mem_isotropy d t ht
  let z := d.stableCommutator g (B.decomposition.lifts.lift t) hm
  obtain ⟨c, hc⟩ := exists_pointExtend_eq p.group z.val z.property
  have he : B.coverMap z.val = B.coverMap g.val * pointExtend F K B.n.group t *
      (B.coverMap g.val)⁻¹ * (pointExtend F K B.n.group t)⁻¹ :=
    (B.abelianLift d).stableCommutator_image g t hm
  refine ⟨c, ?_⟩
  rw [map_mul, pointExtend_map, hc]
  change B.coverMap z.val * pointExtend F K B.n.group t = _
  rw [he, inv_mul_cancel_right]

end ShiftedClass
end Langlands.Endoscopy.Weighted
