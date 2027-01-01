import Langlands.Endoscopy.Weighted.PinnedNormCenter
import Langlands.Endoscopy.Weighted.DiagramRootValues
import Langlands.Endoscopy.Weighted.PinnedFrameMatch
import Langlands.Endoscopy.Weighted.TorsionCoordinatesAxis

/-! # Root field evaluations on a frame with central Galois correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus
open GroupScheme GaloisPointComparison GeometricLie CharZeroLocalField Nonstandard
open DiagramOriginalDirection Langlands.Endoscopy.Weighted.Unramified
attribute [local instance] diagramTopology twistedLeviTopology DiagramOriginalDirection.affineH
  DiagramOriginalDirection.finiteH affineU PinnedField.topology
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F} {P : DiagramFrame D}
  {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))} {I : DiagramJordan D gamma}
  {M a h b g : DiagramPinned F (SeparableClosure F)} {k : M.group ⟶ D.H}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {T : TwistedLeviModel B U m} {E : DiagramOriginalPinning T}
  {L : DiagramLieData M a h b g} {J : PinnedField T}
  {V : P.PinTorus I M k}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

theorem evaluate_value (V : P.PinTorus I M k) (z : affinePoints P.U.toGrp 𝔸) (χ : M.datum.X) :
    (V.evaluate z χ).toMul = TorsionCoordinatesAxis.value P.U (V.coord χ) z := by
  have he (u : rationalPoints (baseChanged F Ω P.U.toGrp)) :
      Lie.affineBaseChangeEquiv F Ω P.U.toGrp Ω (rationalCoeffEquiv Ω _ u) =
        baseChangeCoeffEquiv F Ω P.U.toGrp u := by
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
  have hx := he ((baseChangeCoeffEquiv F Ω P.U.toGrp).symm z)
  rw [MulEquiv.apply_symm_apply] at hx
  rw [TorsionCoordinatesAxis.value_apply]
  exact congrArg (Lie.characterValue (V.coord χ))
    ((Lie.affineBaseChangeEquiv F Ω P.U.toGrp Ω).symm_apply_eq.mpr hx.symm).symm

namespace OrbitMatch
variable (Q : V.OrbitMatch E L) (C : PinnedLevi.Correction J)
  {R : DiagramRootChart L.C (SeparableClosure F) P.U}

/-- In the reference coordinates the discrepancy is exactly the
projection of the pinning cocycle. -/
theorem discrepancy {z : affinePoints P.U.toGrp 𝔸}
    (hz : C.Z.RationalH (affinePointsTarget P.U.toGrp P.b 𝔸 z)) (σ : Ω ≃ₐ[F] Ω) :
    diagramExtensionPoints (CommGroupScheme.groupHom P.d.hom) (σ • z * z⁻¹) =
      diagramExtensionPoints D.ξ (C.Z.z.val σ) := by
  apply DiagramGeometricClassProof.affinePointsTarget_injective (K := Ω) D.u D.maxU.2.1
  rw [DiagramReferenceRegular.conj P.endoscopic, map_mul, map_inv,
    DiagramPinnedOriginProof.target_smul, hz σ, mul_inv_cancel_right, MulAut.conj_apply]
  rw [Subgroup.mem_center_iff.mp (C.Z.centerH σ), mul_inv_cancel_right]

include Q in
theorem invariant (hc : R.coord = V.coord) {z : affinePoints P.U.toGrp 𝔸}
    (hz : C.Z.RationalH (affinePointsTarget P.U.toGrp P.b 𝔸 z)) :
    R.NormInvariant (V.evaluate z) := by
  intro α χ hn σ hχ
  have hd := Q.transport (σ • z * z⁻¹)
  rw [discrepancy C hz σ] at hd
  have hval : ((V.evaluate (σ • z * z⁻¹) χ).toMul : Ω) = 1 := by
    rw [← hd]
    exact C.norm_cocycle Q.coord σ hn
  rw [hc] at hχ
  rw [V.evaluate_value, ← TorsionCoordinatesAxis.value_action, hχ]
  rw [V.evaluate_value, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val] at hval
  exact (mul_inv_eq_one₀ (Units.ne_zero _)).mp hval

variable (hc : R.coord = V.coord) (hγ : C.Z.RationalH gamma)

include Q hc hγ in
theorem invariant_t : R.NormInvariant V.values := by
  rw [← V.evaluate_t]
  apply Q.invariant C hc
  rw [V.image]
  intro σ
  have hε : I.ε = I.unipotent⁻¹ * gamma := eq_inv_mul_iff_mul_eq.mpr I.product.symm
  have he := Subgroup.mem_center_iff.mp (C.Z.centerH σ) I.unipotent⁻¹
  rw [hε, smul_mul', smul_inv', I.rational σ, hγ σ, ← mul_assoc, ← mul_assoc, he]

include Q hc hγ in
theorem invariant_product (A : P.Logarithm I) :
    R.NormInvariant (V.evaluate (V.product A)) := by
  apply Q.invariant C hc
  rw [V.product_image]
  exact hγ

variable {N : Type} [Field N] [Algebra F N] [Algebra N (SeparableClosure F)]
  [IsScalarTower F N (SeparableClosure F)] [IsGalois F N]
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj P.U).toGrp)

/-- Root values of both factors of the group comparison, on one
system of orbit representatives. -/
structure Evaluations (V : P.PinTorus I M k) (A : P.Logarithm I)
    (R : DiagramRootChart L.C Ω P.U)
    (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj P.U).toGrp) where
  torsion : (R.descend hS).RootValues V.values
  group : (R.descend hS).RootValues (V.evaluate (V.product A))

def evaluations (Q : V.OrbitMatch E L) (C : PinnedLevi.Correction J) (hc : R.coord = V.coord)
    (hγ : C.Z.RationalH gamma) (A : P.Logarithm I) : Evaluations V A R hS where
  torsion := (Q.invariant_t C hc hγ).values hS
  group := (Q.invariant_product C hc hγ A).values hS

namespace Evaluations
variable {hS} {A : P.Logarithm I} (d : Evaluations V A R hS)

include hc in
theorem product (i : (R.descend hS).Index) :
    d.group.value i = d.torsion.value i * (R.descend hS).value A.u i := by
  apply DiagramRootChart.RootValues.product hS A.u d.torsion d.group
  intro χ
  rw [PinTorus.product, V.evaluate_mul, V.evaluate_t, evaluate_rational hc]

theorem order : ∃ n : ℕ, 0 < n ∧ (residueChar F).Coprime n ∧
    ∀ i, d.torsion.value i ^ n = 1 := by
  obtain ⟨n, hn, hp, hpow⟩ := V.torsion
  refine ⟨n, hn, hp, d.torsion.pow ?_⟩
  intro i
  rw [← V.evaluate_t, V.evaluate_value, ← Units.val_pow_eq_pow_val, ← map_pow,
    hpow, map_one, Units.val_one]

include Q in
theorem regular (lift : E.Lift) (hs : DiagramTwistedSupportStatement) (hr : E.AmbientRegular gamma)
    (s : L.D.Y →+ Additive ℂˣ) (r : ∀ i, RootFactor ((R.descend hS).rootField i))
    (hk : ∀ i, (r i).kind = ((R.descend hS).orbit i).kind s) (i : (R.descend hS).Index) :
    (r i).Regular (d.group.value i) := d.group.regular (Q.regular lift hs hr A) s r hk i

end Evaluations
end OrbitMatch
end Langlands.Endoscopy.Weighted.DiagramFrame.PinTorus
