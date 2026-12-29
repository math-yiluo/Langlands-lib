import Langlands.Endoscopy.Weighted.FullLeviCoordinates
import Langlands.Endoscopy.LieTrace.OrdinaryModelClasses

/-! # Stable toral classes of full Levi base points in prescribed coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.FullLevi.CoordinateModel

open Nonstandard Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.Nonstandard
open SplittingFieldLift GeometricLie toralCoordinate
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {D D' : BasedDatum.{0,0,0}}

local notation "Ω" => SeparableClosure F

/-- Pull back the character values through the chosen weight isomorphism
and express them over the separable closure. -/
def coordinates (L : RootPairing.Equiv D.datum D'.datum) (φ : Ω ≃ₐ[F] K)
    (X : ToralPoint D' K) : ToralPoint D Ω :=
  (pointTransport φ X).comp L.weightEquiv.toLinearMap

theorem lift_coordinates {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.toGrp.X.hom]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T).toGrp)
    (e : D'.X ≃ₗ[ℤ] geometricCharacters T)
    (L : RootPairing.Equiv D.datum D'.datum) (φ : Ω ≃ₐ[F] K) (X : ToralPoint D' K) :
    toralCoordinate.lift hs (L.weightEquiv.trans e) (coordinates L φ X) =
      toralCoordinate.lift hs e (pointTransport φ X) := by
  apply Additive.toMul.injective
  apply toralCoordinate.ext F Ω T hs
  intro ψ
  obtain ⟨χ, rfl⟩ := (L.weightEquiv.trans e).surjective ψ
  rw [lift_apply, LinearEquiv.trans_apply, lift_apply]
  rfl

variable {A : DiagramPinned F K} {φ : SeparableClosure F ≃ₐ[F] K}
    {L : RootPairing.Equiv D.datum A.datum.datum}

theorem vec_coordinates [IsAffineHom A.pin.torus.toGrp.X.hom] (X : ToralPoint A.datum K) :
    chartVector (T := A.pin.torus) A.pin.inclusion (sepPin φ A.pin).isSplitTorus
        (L.weightEquiv.trans (sepDatum φ A.pin).weightEquiv) (coordinates L φ X) =
      lieKernelMapLinear A.group φ.symm.toAlgHom (DiagramLieCoverTorus.vec A.pin X) := by
  rw [vec_sep, chartVector, LinearMap.comp_apply, lift_coordinates]
  rfl

theorem mem_of_conjugate {Y : Additive (lieKernel A.group F)} {X : ToralPoint A.datum K}
    {g : Lie.AffinePoints A.group Ω}
    (h : adjoint A.group Ω g (lieKernelMapLinear A.group (Algebra.ofId F Ω) Y) =
      lieKernelMapLinear A.group φ.symm.toAlgHom (DiagramLieCoverTorus.vec A.pin X)) :
    Y ∈ stableToralClass A.pin X := by
  apply (DiagramLieCoverTorus.mem_iff_vec A.pin X Y).mpr
  refine ⟨Lie.affineMap A.group φ.toAlgHom g, ?_⟩
  have hm := congrArg (lieKernelMapLinear A.group φ.toAlgHom) h
  rw [adjoint_naturality, lieKernelMapLinear_ofId] at hm
  refine hm.trans ?_
  apply Additive.toMul.injective
  change lieKernelMap A.group φ.toAlgHom (lieKernelMap A.group φ.symm.toAlgHom _) = _
  rw [← lieKernelMap_comp, show φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id F K from
    AlgHom.ext fun x => φ.apply_symm_apply x, lieKernelMap_id]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut}
    {hG : IsConnectedReductive A.group} {B : IntegralModel ↥𝒪[F] F A.group}
    {hB : IsReductive B.group} (R : CoordinateModel A hG B hB π ρ φ L)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The base point determined by a local family represents the stable class
of the original toral point, even when its pinning has different coordinates. -/
theorem ambientBase_mem (U : LocalLieFamily R.levi e) (b : RegularParameter π ρ Set.univ)
    (X : ToralPoint A.datum K) (hx : toralOrbit Set.univ (coordinates L φ X) = b.val) :
    U.ambientBase b ∈ stableToralClass A.pin X := by
  have hT : IsTorus A.pin.torus.toGrp := ⟨K, inferInstance, inferInstance, A.pin.isSplitTorus⟩
  have : IsAffineHom A.pin.torus.toGrp.X.hom := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨z, hz, -, -, -, -, -, -, g₁, hg₁, -⟩ := U.represents b (coordinates L φ X) hx
  have hd : R.levi.Diagonalizes (U.y b) (coordinates L φ X) g₁ := ⟨z.ξ, hz ▸ z.tangent, hg₁⟩
  have ha := ConjugatesTori.adjoint_chartVector R.conjugates (sepPin φ A.pin).isSplitTorus
    R.Q.isSplitTorus (leviCoordinates R.Q.toSplitPinning R.E).weight (coordinates L φ X)
  rw [R.weight, vec_coordinates (A := A) (L := L) (φ := φ)] at ha
  let g₂ : Points Ω A.group := g₁
  let y : RationalLie.Space A.group := U.y b
  have he : adjoint A.group Ω g₂ (extend Ω A.group y).val =
      chartVector (T := R.Q.torus) R.Q.inclusion R.Q.isSplitTorus
        (leviCoordinates R.Q.toSplitPinning R.E).weight (coordinates L φ X) :=
    LocalLevi.diagonalizes_iff.mp hd
  change Lie.targetMapLinear (𝟙 A.group) F y ∈ _
  rw [targetMapLinear_id]
  refine mem_of_conjugate (A := A) (φ := φ) (g := R.m⁻¹ * g₂) ?_
  change adjoint A.group Ω (R.m⁻¹ * g₂) (extend Ω A.group y).val = _
  rw [map_mul, Module.End.mul_apply, he, ← ha, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

end Langlands.Endoscopy.Weighted.FullLevi.CoordinateModel
