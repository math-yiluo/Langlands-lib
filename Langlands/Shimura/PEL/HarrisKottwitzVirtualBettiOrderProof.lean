import Langlands.Shimura.PEL.HarrisKottwitzVirtualBettiOrder
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLatticeOrderProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMIndexStatement

/-! # Even order of the rational Betti determinant -/

noncomputable section
open Module NumberField Langlands.AbelianScheme
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzDual

namespace WittQuadratic

private theorem no_root_mod_p
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {τ : L →+* ℂ} {θ : ℂ →+* PadicAlgCl p} {C : WittClosure p k}
    (Q : WittQuadratic C θ τ) (h : frobeniusPerm L p θ τ ≠ τ) (z : ZMod p) :
    z ^ 2 - Q.t * z + Q.d ≠ 0 := by
  intro hz
  let j := ZMod.castHom (dvd_refl p) k
  let ρ : WittVector p k →+* k := WittVector.constantCoeff
  have hfix : j z ^ p = j z := by rw [← map_pow, ZMod.pow_card]
  obtain ⟨ha, hb⟩ := Q.frobenius_swaps h
  have h₁ : ρ Q.a ^ p = ρ Q.b :=
    (WittVector.coeff_frobenius_charP p Q.a 0).symm.trans (congrArg ρ ha)
  have h₂ : ρ Q.b ^ p = ρ Q.a :=
    (WittVector.coeff_frobenius_charP p Q.b 0).symm.trans (congrArg ρ hb)
  have hz' := congrArg j hz
  have hs := congrArg ρ Q.sum
  have hm := congrArg ρ Q.prod
  rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_intCast, map_zero] at hz'
  rw [map_add, map_intCast] at hs
  rw [map_mul, map_intCast] at hm
  have hf : (j z - ρ Q.a) * (j z - ρ Q.b) = 0 := by
    linear_combination hz' - j z * hs + hm
  rcases mul_eq_zero.mp hf with hza | hzb
  · rw [sub_eq_zero.mp hza] at hfix
    exact Q.reduction_ne (hfix.symm.trans h₁)
  · rw [sub_eq_zero.mp hzb] at hfix
    exact Q.reduction_ne (h₂.symm.trans hfix)

private local instance {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] :
    CharZero (FractionRing (WittVector p k)) := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

/-- The two blocks of the field basis have nonzero period determinant of even Witt order
when Frobenius exchanges the embeddings of the quadratic field. -/
theorem bettiOrder
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {M : Type} [Field M] [NumberField M] [IsCMField M] [Algebra L M]
    {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
    {τ : L →+* ℂ} {θ : ℂ ≃+* PadicAlgCl p} {C : WittClosure p k} {r : ℕ} {g : M}
    (Q : WittQuadratic C θ.toRingHom τ) (T : VirtualCMModel θ r g)
    (u : ComplexExponentialSystem) (f : u.RegularPeriodFrame T.complexAction)
    {I : Type} [Fintype I] [DecidableEq I] (b : Basis I L M)
    (w : Basis (I ⊕ I) ℤ (u.obj T.complexFibre).periodLattice) :
    Q.BettiOrderStatement T u f b w := by
  let := u.periodModule T.complexAction
  let := u.periodModule_isScalarTower T.complexAction
  intro h
  have hq : (Q.x : L) ^ 2 - Q.t * (Q.x : L) + Q.d = 0 := by
    simpa only [map_add, map_sub, map_pow, map_mul, map_intCast, map_zero] using
      congrArg (algebraMap (𝓞 L) L) Q.equation
  let e := f.restrictScalars ℚ
  have hs (y : (u.obj T.complexFibre).periodLattice) :
      ∃ z : (u.obj T.complexFibre).periodLattice,
        e ((Q.x : L) • e.symm ((1 : ℚ) ⊗ₜ[ℤ] y)) = (1 : ℚ) ⊗ₜ[ℤ] z := by
    rw [Algebra.smul_def]
    exact T.periodFrame_integral u f (algebraMap (𝓞 L) (𝓞 M) Q.x) y
  obtain ⟨hD, hEven⟩ := quadraticLatticeOrder (Q.x : L) Q.t Q.d hq
    (Q.no_root_mod_p h) e hs b w
  have hm : LinearMap.toMatrix (CrystalPeriod.jointFieldBasis b Q) (w.baseChange ℚ)
      e.toLinearMap = (w.baseChange ℚ).toMatrix (e ∘ CrystalPeriod.jointFamily b Q) := by
    ext i j
    rw [LinearMap.toMatrix_apply, CrystalPeriod.jointFieldBasis_apply, Basis.toMatrix_apply]
    rfl
  rw [hm]
  refine ⟨hD, ?_⟩
  exact (wittOrder_rational p k (Units.mk0 _ hD)).symm ▸ hEven

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
