import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateMultiplicity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAwayProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateRankProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateBrauerProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateCornerProof

/-! # A faithful p-adic action gives a scalar commutant on a virtual factor -/
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private virtualTateChart from Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateAwayProof

set_option maxHeartbeats 1000000 in
theorem virtualMultiplicityOne {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X : VirtualTwist v r) {M : Type} [Field M] [NumberField M] [IsTotallyComplex M]
    (ρ : M →ₐ[ℚ] End0 X.abelian) (g : M) (d : ℕ) (V : Type)
    [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] :
    VirtualMultiplicityOneStatement X ρ g d V := by
  intro hρ hg hd hV hp
  obtain ⟨Fp, ip⟩ := hp
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  obtain ⟨alg, tower, scal, away⟩ := virtualAwaySplitting X ρ g hg
  have : Nontrivial C := by
    refine ⟨algebraMap M C 0, algebraMap M C 1, fun h => ?_⟩
    exact zero_ne_one (hρ ((scal _).symm.trans ((congrArg Subtype.val h).trans (scal _))))
  obtain ⟨ℓ, hℓ, prime⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨prime⟩
  have hne : ℓ ≠ p := by omega
  let W := AlgebraicClosure ℚ_[ℓ]
  let : Algebra M W := (IsAlgClosed.lift : M →ₐ[ℚ] W).toRingHom.toAlgebra
  obtain ⟨n, ⟨e⟩⟩ := away ℓ hne W
  have hc := Langlands.CentralSimple.finrank_eq_matrix_size M C W n e
  have hn : n ≠ 0 := by
    rintro rfl
    exact one_ne_zero (e.injective (Subsingleton.elim _ _))
  have : FiniteDimensional M C := Module.finite_of_finrank_pos (by
    rw [hc]; exact Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn))
  obtain ⟨fin, dim, F, hi, he, full⟩ := virtualTateChart X ρ g hg ℓ hne d hd
  have rank := (virtualEndRank (M := M) F n hi hc).1.mp (by
    intro y hy
    apply full y
    intro a
    have ha := hy a
    rw [he, one_smul, scal] at ha
    exact ha)
  have fp := (virtualEndRank (M := M) Fp n ip hc).1.mpr (hV.trans (dim.symm.trans rank))
  obtain ⟨m, hm, ⟨u⟩⟩ := virtualBrauer M C (by
    intro l _ E _ _ _
    by_cases h : l = p
    · subst l
      exact virtualLocalEnd (M := M) Fp E ip fp
    exact away l h E)
  apply virtualScalarCommutant X ρ g hg
  refine ⟨m, u.symm.restrictScalars ℚ, hm, fun a => ?_⟩
  exact (congrArg Subtype.val (u.symm.commutes a)).trans (scal a)

end Langlands.Shimura.PEL.KottwitzPointCount
