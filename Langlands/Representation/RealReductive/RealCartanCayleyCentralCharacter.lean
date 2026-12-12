import Langlands.Algebra.AdjointExponential
import Langlands.Algebra.HarishChandra.CartanVermaTransport
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof
import Langlands.Representation.RealReductive.RealCartanInverseCayley

/-! # The shifted central scalar under an inverse Cayley transform -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieEnvelopingEquiv
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

/-- The lift of an exponential adjoint automorphism fixes the enveloping center. -/
theorem complexExpAdjoint_enveloping_apply_center (X : R.complexLieAlgebra)
    (z : R.envelopingCenter) : center (enveloping (R.complexExpAdjoint X)) z = z := by
  let b := Module.finBasis ℂ R.complexLieAlgebra
  obtain ⟨B, hB, hfix⟩ := exists_exp_ad_lift b X
  have hB' : B = (R.complexExpAdjoint X).toLieHom := by
    apply LieHom.ext
    intro y
    have hmat : LinearMap.toMatrix b b B.toLinearMap =
        LinearMap.toMatrix b b (expAd R.complexLieAlgebra X) :=
      hB.trans (toMatrix_expAd b X).symm
    exact LinearMap.congr_fun ((LinearMap.toMatrix b b).injective hmat) y
  apply Subtype.ext
  change LieEnvelopingEquiv.map (R.complexExpAdjoint X).toLieHom z.val = z.val
  rw [← hB']
  exact hfix z.val fun v => (Subalgebra.mem_center_iff.mp z.property v).symm

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α) (hh : R.IsCartanSubalgebra h)

local notation "H" => complexifiedLieSubalgebra h
local notation "K" => complexifiedLieSubalgebra (P.inverseCayleyCartan hh)
local notation "Xrot" => ((Real.pi / 2 : ℂ) • P.rotationGenerator)
local notation "e" => R.complexExpAdjoint Xrot

/-- The inverse Cayley automorphism restricted to the complexified Cartans. -/
def inverseCayleyComplexEquiv : H ≃ₗ⁅ℂ⁆ K :=
  (e).ofSubalgebras H K (P.inverseCayleyCartan_complexification hh).symm

/-- The inverse Cayley transform acts trivially on the common root kernel. -/
theorem inverseCayleyComplexEquiv_one_tmul_of_root_zero (x : h) (hx : (α x).re = 0) :
    (P.inverseCayleyComplexEquiv hh (complexifiedLieSubalgebraEquiv h (1 ⊗ₜ[ℝ] x)) :
      R.complexLieAlgebra) = (1 : ℂ) ⊗ₜ[ℝ] (x : R.lieAlgebra) := by
  change expAd _ Xrot ((1 : ℂ) ⊗ₜ[ℝ] (x : R.lieAlgebra)) = _
  rw [P.expAd_quarterTurn_apply, hx]
  simp

/-- The coroot maps to `-i` times the compact direction of the root triple. -/
theorem inverseCayleyComplexEquiv_coroot :
    (P.inverseCayleyComplexEquiv hh (complexifiedLieSubalgebraEquiv h (1 ⊗ₜ[ℝ] P.coroot)) :
      R.complexLieAlgebra) = (-Complex.I) ⊗ₜ[ℝ] P.compactDirection := by
  change expAd _ Xrot ((1 : ℂ) ⊗ₜ[ℝ] (P.coroot : R.lieAlgebra)) = _
  rw [P.expAd_quarterTurn_apply, P.coroot_value]
  norm_num

set_option maxHeartbeats 600000 in
/-- A compact-side infinitesimal parameter composed with the inverse Cayley
map has the same shifted scalar on the center in every split-side chamber. -/
theorem shiftedVermaCentralCharacter_inverseCayley (B : WeightBasis H) (C : WeightBasis K)
    (hC : IsSplitCartan H) (hK : IsSplitCartan K)
    {X : H} (hX : IsRealRegular H X) {Y : K} (hY : IsRealRegular K Y)
    (ν : K →ₗ[ℂ] ℂ) (z : R.envelopingCenter) :
    highestWeightVermaCentralCharacter hK hY (ν - C.rho Y) z =
      highestWeightVermaCentralCharacter hC
        hX (ν.comp (P.inverseCayleyComplexEquiv hh).toLinearEquiv.toLinearMap - B.rho X) z := by
  let f := P.inverseCayleyComplexEquiv hh
  have hcomp : (ν.comp f.toLinearEquiv.toLinearMap).comp f.symm.toLinearEquiv.toLinearMap = ν := by
    ext y
    change ν (f (f.symm y)) = ν y
    rw [f.apply_symm_apply]
  have h := B.shiftedVermaCentralCharacter_mapLieEquiv e
    (P.inverseCayleyCartan_complexification hh).symm C hC hK hX hY
    (ν.comp f.toLinearEquiv.toLinearMap) z
  change highestWeightVermaCentralCharacter hK hY
      ((ν.comp f.toLinearEquiv.toLinearMap).comp f.symm.toLinearEquiv.toLinearMap - C.rho Y)
      (center (enveloping e) z) = _ at h
  rw [hcomp, R.complexExpAdjoint_enveloping_apply_center] at h
  exact h

end RealCartanRootTriple

end Langlands.RealReductive.RealReductiveGroup
