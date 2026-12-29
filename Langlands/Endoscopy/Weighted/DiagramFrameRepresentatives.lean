import Langlands.Endoscopy.Weighted.DiagramFrameOrbit
import Langlands.Endoscopy.Weighted.TwistEmbedding
import Langlands.Endoscopy.Weighted.StableToralClassProof

/-! # Rational conjugacy representatives inside the connected centralizer -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open LeviCoverIndexProof DescentLeviTransportProof StableToralClassProof
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
attribute [local instance] diagramTopology affineG

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} {A : L.Parameter O δ}
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "ι₀" => twistRationalMap F D.G
local notation "T₀" => A.residual.twist

/-- Once the class has a rational point it is exactly the stable class
of any such point. -/
theorem orbitAt_iff (R : A.residual.twist.Rebase y) (u : Additive (lieKernel R.twist.D F))
    (hu : u ∈ A.orbitAt R) (v : Additive (lieKernel R.twist.D F)) : letI := R.red.isAffineHom
    v ∈ A.orbitAt R ↔ LieConjugateOver Ω u v := by
  have := R.red.isAffineHom
  obtain ⟨g, hg⟩ := hu
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h⁻¹ * g, ?_⟩
    rw [adjoint_mul_apply, hg, ← hh, adjoint_inv_apply]
  · rintro ⟨h, hh⟩
    refine ⟨g * h⁻¹, ?_⟩
    rw [adjoint_mul_apply, ← hh, adjoint_inv_apply, hg]

namespace Family
variable (V : A.Family) (i : V.Y) (R : A.residual.twist.Rebase (V.t i))
local notation "D₁" => R.twist.D
local notation "f₁" => R.twist.i

/-- Identify the actual group acting on representatives in the centralizer
with the conjugated rational subgroup in the count. -/
theorem rational_iff (a : D.G.affinePoints 𝔸) : a ∈ V.neutral i ↔
    ∃ g : Lie.AffinePoints (D₁) F, GaloisPoint.extend F Ω D.G
      ((D₁).affinePointsTarget (f₁) (CommAlgCat.of F F) g) = a := by
  have := R.red.isAffineHom
  have : IsAffine (D₁).X.left := isAffine_of_isAffineHom (D₁).X.hom
  have : Mono (f₁).hom.hom := R.closed.mono_overHom
  have he (r : rationalPoints (D₁)) : GaloisPoint.extend F Ω D.G
      ((D₁).affinePointsTarget (f₁) (CommAlgCat.of F F) (rationalCoeffEquiv F (D₁) r)) =
      ι₀ (rationalPoints.map (f₁) r) := by
    rw [← target_extend]
    exact (pointExtend_map (K := Ω) (f₁) r).symm
  unfold neutral rationalConjugate rationalTwistSubgroup
  rw [← R.neutral]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨g, hg⟩ := Subgroup.mem_comap.mp hr
    change g ≫ (f₁).hom.hom = pointExtend F Ω D.G r at hg
    have hfix (σ : Ω ≃ₐ[F] Ω) : GaloisPoint.conjugate F Ω (D₁) σ g = g := by
      apply (cancel_mono (f₁).hom.hom).mp
      rw [← conjugate_comp (f₁), hg, conjugate_pointExtend]
    obtain ⟨u, rfl⟩ := exists_pointExtend_eq (D₁) g hfix
    exact ⟨rationalCoeffEquiv F (D₁) u, (he u).trans ((pointExtend_map (f₁) u).trans hg)⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨r, rfl⟩ := (rationalCoeffEquiv F (D₁)).surjective g
    exact ⟨_, ⟨pointExtend F Ω (D₁) r, (pointExtend_map (K := Ω) (f₁) r).symm⟩, (he r).symm⟩

/-- Pull each representative back along the orbit bijection. -/
def representative (q : V.S i) : Additive (lieKernel (D₁) F) :=
  ((A.orbit_bijOn R).surjOn (V.lie.1 i q.property)).choose

theorem representative_mem (q : V.S i) : V.representative i R q ∈ A.orbitAt R :=
  ((A.orbit_bijOn R).surjOn (V.lie.1 i q.property)).choose_spec.1

theorem representative_image (q : V.S i) : letI := R.red.isAffineHom
    leviLieTransport Ω (f₁) (V.representative i R q) = q.val :=
  ((A.orbit_bijOn R).surjOn (V.lie.1 i q.property)).choose_spec.2

/-- Every fibre, including the empty fibre, uses precisely the rational
conjugacy classes of its neutral group. -/
theorem representatives : letI := R.red.isAffineHom
    LieOrbitRepresentatives (rationalPoints (D₁)) (A.orbitAt R) (V.representative i R) := by
  have := R.red.isAffineHom
  have : Mono (f₁).hom.hom := R.closed.mono_overHom
  have : Smooth D.G.X.hom := D.redG.smooth
  have hinj : Function.Injective (leviLieTransport Ω (f₁)) := fun _ _ h =>
    Lie.targetMapLinear_injective (f₁) F (Lie.lieKernelMapLinear_base_injective F Ω D.G h)
  refine ⟨V.representative_mem i R, ?_, ?_⟩
  · intro v hv
    obtain ⟨z, hz, a, ha, he⟩ := V.lie.2.1 i _ ((A.orbit_bijOn R).mapsTo hv)
    obtain ⟨g, rfl⟩ := (V.rational_iff i R a).mp ha
    obtain ⟨r, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F (D₁)).surjective g
    refine ⟨⟨z, hz⟩, r, hinj ?_⟩
    exact (transport_adjoint (K := Ω) (f₁) (AffineWeil.sectionsCoeffEquiv F (D₁) r)
      (V.representative i R ⟨z, hz⟩)).trans (by rw [V.representative_image]; exact he)
  · rintro q q' ⟨r, hr⟩
    let g := AffineWeil.sectionsCoeffEquiv F (D₁) r
    have h := (transport_adjoint (K := Ω) (f₁) g (V.representative i R q)).symm.trans
      (congrArg (leviLieTransport Ω (f₁)) hr)
    rw [V.representative_image, V.representative_image] at h
    exact Subtype.ext (V.lie.2.2 i _ q.property _ q'.property _
      ((V.rational_iff i R _).mpr ⟨g, rfl⟩) h)

end Family
end Langlands.Endoscopy.Weighted.DiagramFrame.Logarithm.Parameter
