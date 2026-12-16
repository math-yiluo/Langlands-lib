import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameDegreeStatement
import Langlands.AbelianScheme.DieudonneIsogenyIndexProof

/-! # The Witt order of the determinant of an integral frame operator -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

private theorem dual_baseChange {W V R : Type} [CommRing W] [AddCommGroup V] [Module W V]
    [Fintype R] [DecidableEq R] (F : Type) [Field F] [Algebra W F] (v : Module.Basis R W V)
    (a : R) : (v.baseChange F).dualBasis a = Module.Dual.baseChange F (v.dualBasis a) := by
  apply (TensorProduct.isBaseChange W V F).algHom_ext
  intro x
  change (v.baseChange F).dualBasis a (1 ⊗ₜ[W] x) = Module.Dual.baseChange F (v.dualBasis a) (1 ⊗ₜ[W] x)
  rw [Module.Basis.dualBasis_apply, Module.Basis.baseChange_repr_tmul,
    Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply]

/-- The duality isomorphism has index zero, so the order comes entirely
from the integral pullback by the isogeny. -/
theorem frameDegree : FrameDegreeStatement := by
  intro p hp k hk hc hchar hperfect P B Y d c Δ i f hf z R hR hR' v op e O
  let W := WittVector p k
  let F := FractionRing (WittVector p k)
  let ι := algebraMap W F
  let t := (pDivisibleGroupFunctor (CommRingCat.of k) p).map f
  let φ := (d.D.pull t).val
  let l := weilDualLift (P := P) (B := B) (Y := Y) (Δ := Δ) i
  let ψ := φ.comp l.toLinearMap
  obtain ⟨hinj, hlen⟩ := FiniteDieudonneRealization.isogenyIndex d.D f hf z
  obtain ⟨hn, ho⟩ := wittOrder_matrix_eq_index p k v.dualBasis v ψ (hinj.comp l.injective)
  have he : O = ι.mapMatrix (LinearMap.toMatrix v.dualBasis v ψ) := by
    ext a b
    change (v.baseChange F).dualBasis a (op ((v.baseChange F).dualBasis b)) =
      ι ((LinearMap.toMatrix v.dualBasis v ψ) a b)
    rw [dual_baseChange, dual_baseChange, LinearMap.toMatrix_apply]
    dsimp only [op, frameOperator, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [extendDualLift_baseChange, Δ.pull_ofHom]
    change Module.Dual.baseChange F (v.dualBasis a) ((φ.baseChange F) (1 ⊗ₜ[W] l (v.dualBasis b))) = _
    rw [LinearMap.baseChange_tmul,
      Module.Dual.baseChange_apply_tmul, Module.Basis.dualBasis_apply, Algebra.smul_def, mul_one]
    rfl
  erw [he, ← RingHom.map_det, ho]
  refine ⟨(map_ne_zero_iff ι (IsFractionRing.injective W F)).mpr hn, ?_⟩
  rw [wittIndex, show LinearMap.range ψ = LinearMap.range φ from
    LinearMap.range_comp_of_range_eq_top _ l.range]
  exact congrArg Nat.cast hlen

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
