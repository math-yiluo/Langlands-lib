import Langlands.Endoscopy.Weighted.LocalFaceEmbedding
import Langlands.Endoscopy.Weighted.ToralClasses
import Langlands.Endoscopy.Weighted.LeviHeightProof
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Comparing base vectors and heights through a common torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard toralCoordinate MulAction
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {C : LocalLevi π ρ S} {C' : LocalLevi π ρ' S'} {ν : cocharacterLattice C.P.torus}
local notation "Ω" => SeparableClosure F
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

namespace LocalLevi.FaceEmbedding

/-- The map on pinned tori respects the base Levi isomorphism and pulls
back geometric characters by the designated lattice identification. -/
structure Torus (J : C.FaceEmbedding C' ν) (d : D'.X ≃ₗ[ℤ] D.X) where
  iso : C.P.torus ≅ C'.P.torus
  comp : CommGroupScheme.groupHom iso.hom ≫ C'.P.inclusion = C.P.inclusion ≫ J.levi.hom
  weight : ∀ χ, (CB).map iso.hom ≫ C'.L.weight χ = C.L.weight (d χ)

namespace Torus
variable {J : C.FaceEmbedding C' ν} {d : D'.X ≃ₗ[ℤ] D.X} (T : J.Torus d)

include T in
theorem restrict (χ : rationalCharacters C.M) :
    LeviHeight.restrict C.P C.L χ =
      d (LeviHeight.restrict C'.P C'.L (characterRestrict J.levi.inv χ)) := by
  apply C.L.weight.injective
  rw [← T.weight, LeviHeightProof.weight_restrict, LeviHeightProof.weight_restrict,
    ← characterLattice.baseChange_precomp]
  apply congrArg (characterLattice.baseChange _ _)
  change Additive.ofMul (C.P.inclusion ≫ χ.toMul) = Additive.ofMul
    (CommGroupScheme.groupHom T.iso.hom ≫ C'.P.inclusion ≫ J.levi.inv ≫ χ.toMul)
  rw [← Category.assoc, T.comp, Category.assoc, Iso.hom_inv_id_assoc]

variable {X : ToralPoint D (SeparableClosure F)} {X' : ToralPoint D' (SeparableClosure F)}
    (hx : ∀ χ, X (d χ) = X' χ)

include hx in
theorem tangent : Lie.targetMapLinear (CommGroupScheme.groupHom T.iso.hom) Ω
    (lift C.P.isSplitTorus C.L.weight X) = lift C'.P.isSplitTorus C'.L.weight X' := by
  let t := (lift C.P.isSplitTorus C.L.weight X).toMul
  let z := (Lie.kernelBaseChangeEquiv F Ω C.P.torus.toGrp Ω).symm t
  have ht : Lie.kernelBaseChangeEquiv F Ω C.P.torus.toGrp Ω z = t :=
    (Lie.kernelBaseChangeEquiv F Ω C.P.torus.toGrp Ω).apply_symm_apply _
  apply Additive.toMul.injective
  change Lie.targetMap (CommGroupScheme.groupHom T.iso.hom) Ω t = _
  rw [← ht, ← Lie.kernelBaseChangeEquiv_target]
  apply toralCoordinate.ext F Ω C'.P.torus C'.P.isSplitTorus
  intro ψ
  obtain ⟨χ, rfl⟩ := C'.L.weight.surjective ψ
  refine Eq.trans ?_ (lift_apply C'.P.isSplitTorus C'.L.weight X' χ).symm
  rw [toralCoordinate, MulEquiv.symm_apply_apply]
  have hv := (congrArg (toralCoordinate F Ω C.P.torus t) (T.weight χ)).trans
    ((lift_apply C.P.isSplitTorus C.L.weight X (d χ)).trans (hx χ))
  change (Lie.characterValue ((CB).map T.iso.hom ≫ C'.L.weight χ) z.val : DualNumber Ω).snd = X' χ at hv
  rw [Lie.characterValue_comp] at hv
  exact hv

include T hx in
theorem diagonal : Lie.targetMapLinear J.levi.hom Ω (C.diagonalVector X) = C'.diagonalVector X' := by
  unfold diagonalVector toralCoordinate.chartVector
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← T.comp,
    Lie.targetMapLinear_comp, LinearMap.comp_apply, T.tangent hx]

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {e' : V ≃ₗ[ℝ] RealCocharacters D'}
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e')
    {b : RegularParameter π ρ S} {b' : RegularParameter π ρ' S'}

include T hx in
theorem correspond (hb : toralOrbit S X = b.val) (hb' : toralOrbit S' X' = b'.val) :
    Correspond Ω J.levi (U.y b) (U'.y b') := by
  obtain ⟨m, hm⟩ := U.base_diagonalizes hb
  obtain ⟨m', hm'⟩ := U'.base_diagonalizes hb'
  let a : Points Ω C'.M := m ≫ J.levi.hom.hom.hom
  refine ⟨a⁻¹ * m', ?_⟩
  rw [mul_smul, inv_smul_eq_iff]
  refine (diagonalizes_iff.mp hm').trans ((T.diagonal hx).symm.trans ?_)
  rw [← diagonalizes_iff.mp hm, lieKernelHomLinear_adjoint]
  have he : Lie.targetMapLinear J.levi.hom Ω (extend Ω C.M (U.y b)).val =
      (extend Ω C'.M (Lie.targetMapLinear J.levi.hom F (U.y b))).val :=
    lieKernelHomLinear_map J.levi.hom (Algebra.ofId F Ω) (U.y b)
  rw [he]
  rfl

end Torus
end LocalLevi.FaceEmbedding
end Langlands.Endoscopy.Weighted
