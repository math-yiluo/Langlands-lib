import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.ComplexTwistedOrbitalSupportStatement
import Langlands.Representation.RealReductive.TwistedConjugacyInKProof
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.TwistedClassCount
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Proof of the support criterion for regular twisted orbits -/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula MeasureTheory
open Langlands.RealReductive.UnitaryEulerPoincare
open scoped Matrix.Norms.L2Operator

set_option autoImplicit false

variable {n : ℕ}

local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem isElliptic_of_mem_compactUnitary {g : G} (hg : g ∈ K) : IsElliptic g := by
  have hg' := (mem_compactUnitary_iff_star g).mp hg
  have hMatrix : matrixOf g ∈ unitary M := Unitary.mem_iff.mpr
    ⟨congrArg matrixOf (show star g * g = 1 by rw [hg', inv_mul_cancel]),
      congrArg matrixOf (show g * star g = 1 by rw [hg', mul_inv_cancel])⟩
  intro z hz
  exact spectrum.norm_eq_one_of_unitary hMatrix (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    (Polynomial.isRoot_of_mem_roots hz))

private theorem isElliptic_twistedNorm_iff_meets_compact
    (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : M) (hJ : star J = J)
    (hσ : ∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J)
    (δ : G) (hReg : ClozelRealPlace.IsRegular (σ.twistedNorm δ)) :
    IsElliptic (σ.twistedNorm δ) ↔ ∃ x : G, twistedConj σ.inverseUnits x δ ∈ K := by
  obtain ⟨j, hj, hjStar, hj₂⟩ := exists_hermitian_twist_unit σ J hJ hσ
  have hjInv : j⁻¹ = j := mul_eq_one_iff_inv_eq.mp hj₂
  have hjK : j ∈ K := (mem_compactUnitary_iff_star j).mpr (hjStar.trans hjInv.symm)
  let κ := compactInvolution n
  have hκ (X : MatrixAlgebra n) : κ X () =
      signatureMatrix n n * star (X ()) * signatureMatrix n n := by
    have hId : signatureMatrix n n = 1 := by simp [signatureMatrix, Matrix.diagonal_one]
    rw [hId, one_mul, mul_one]
    exact congrFun (compactInvolution_apply_eq_star X) ()
  have hκInv (x : G) : κ.inverseUnits x = star x⁻¹ := by
    simpa using inverseUnits_eq_twist_star κ
      (J := (1 : M)) (fun X => by simp [κ, compactInvolution_apply_eq_star]) (j := 1) rfl x
  have hNorm (g : G) : κ.twistedNorm (g * j) = σ.twistedNorm g := by
    rw [AlgebraInvolution.twistedNorm, AlgebraInvolution.twistedNorm, hκInv,
      inverseUnits_eq_twist_star σ hσ hj, mul_inv_rev, star_mul, hjInv, hjStar]
    group
  constructor
  · intro hEll
    obtain ⟨d, hd, hc⟩ := exists_isConj_unitDiagonal hReg hEll
    choose e he using fun i => IsAlgClosed.exists_pow_nat_eq (d i) (n := 2) (by decide)
    have heNorm (i : Fin n) : ‖e i‖ = 1 := by
      have h := congrArg norm (he i)
      rw [norm_pow, hd i] at h
      nlinarith [norm_nonneg (e i)]
    have hD : κ.twistedNorm (signedDiagonal e heNorm (fun _ => true)) = unitDiagonal d hd := by
      rw [twistedNorm_signedDiagonal κ hκ, unitDiagonal_eq_diagUnit, diagUnit_eq_iff]
      exact funext fun i => (pow_two (e i)).symm.trans (he i)
    have hκReg : ClozelRealPlace.IsRegular
        (κ.twistedNorm (signedDiagonal e heNorm (fun _ => true))) := by
      rw [hD]
      exact (isRegular_iff_and_isElliptic_iff_of_isConj hc).1.mp hReg
    have hc' : IsConj (κ.twistedNorm (δ * j))
        (κ.twistedNorm (signedDiagonal e heNorm (fun _ => true))) := by
      rw [hNorm, hD]
      exact hc
    obtain ⟨s, x, _, hx⟩ := exists_isTwistedConjugate_signedDiagonal κ hκ e heNorm hκReg
      (δ * j) hc'
    have hx' : twistedConj κ.inverseUnits x⁻¹ (δ * j) = signedDiagonal e heNorm s := by
      rw [← (show twistedConj κ.inverseUnits x (signedDiagonal e heNorm s) = δ * j from hx),
        twistedConj_mul, mul_inv_cancel, twistedConj_one]
    have hSigned : signedDiagonal e heNorm s ∈ K := by
      have hs (i : Fin n) : ‖signOf (s i) * e i‖ = 1 := by
        rw [norm_mul, norm_signOf, heNorm i, one_mul]
      change diagUnit (fun i => signOf (s i) * e i) _ ∈ K
      rw [← unitDiagonal_eq_diagUnit _ hs]
      exact unitDiagonal_mem_unitary κ hκ _ hs
    have hTransport : twistedConj σ.inverseUnits x⁻¹ δ * j = signedDiagonal e heNorm s := by
      rw [← hx', twistedConj_apply κ.inverseUnits x⁻¹, hκInv]
      exact twistedConj_mul_hermitian_twist_unit σ hσ hj hj₂ x⁻¹ δ
    have hk : twistedConj σ.inverseUnits x⁻¹ δ * j ∈ K := hTransport ▸ hSigned
    exact ⟨x⁻¹, by
      simpa [mul_assoc] using Subgroup.mul_mem K hk (Subgroup.inv_mem K hjK)⟩
  · rintro ⟨x, hx⟩
    let g := twistedConj σ.inverseUnits x δ
    have hθg : σ.inverseUnits g ∈ K := by
      rw [inverseUnits_eq_twist_star σ hσ hj, star_inv, (mem_compactUnitary_iff_star g).mp hx,
        inv_inv]
      exact Subgroup.mul_mem K (Subgroup.mul_mem K hjK hx) hjK
    have hgNorm := isElliptic_of_mem_compactUnitary (Subgroup.mul_mem K hx hθg)
    have hc : IsConj (σ.twistedNorm δ) (σ.twistedNorm g) := by
      refine isConj_iff.mpr ⟨x⁻¹, ?_⟩
      rw [show g = twistedConj σ.inverseUnits x δ from rfl,
        AlgebraInvolution.twistedNorm_twistedConj, inv_inv]
    exact (isRegular_iff_and_isElliptic_iff_of_isConj hc).2.mpr hgNorm

theorem complexTwistedOrbitalSupport (n : ℕ) : ComplexTwistedOrbitalSupportStatement n := by
  intro σ J hJ hσ δ hReg
  have hEll := isElliptic_twistedNorm_iff_meets_compact σ J hJ hσ δ hReg
  refine ⟨hEll, ?_⟩
  intro R hK B hNonell
  have hClosed := isClosed_twistedOrbit_of_isRegular σ δ hReg
  have hW : (complexTwistedOrbit σ δ)ᶜ ∈ nhdsSet (R.maximalCompact : Set (ComplexGroup n)) := by
    apply hClosed.isOpen_compl.mem_nhdsSet.mpr
    rw [hK]
    rintro g hg ⟨x, rfl⟩
    exact hNonell (hEll.mpr ⟨x, hg⟩)
  obtain ⟨ε, hε, hTube⟩ := cartanTubeNeighborhood R B _ hW
  refine ⟨ε, hε, ?_⟩
  intro r hr f hf _ ν
  have hzero : twistedOrbitFunction σ.inverseUnits δ f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f (twistedConj σ.inverseUnits x δ) = 0
      by_contra h
      have hn := hTube r hr (hf (subset_tsupport f h))
      exact hn ⟨x, rfl⟩
  rw [twistedOrbitalIntegral, hzero]
  exact integral_zero _ _

end Langlands.RealReductive
