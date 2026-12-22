import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.Endoscopy.Rigid.GerbeLevels
import Langlands.Endoscopy.Rigid.GerbeNormGroups
import Langlands.Endoscopy.Rigid.LevelVanishing

/-! # `H¹(Γ, u) = 0` (Kaletha 2016, Theorem 3.1, first half)

T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
Theorem 3.1: for a local field `F` of characteristic zero with separable closure `K`, every
continuous crossed homomorphism `Γ → u(K)` of the absolute Galois group `Γ = Gal(K/F)` into
Kaletha's profinite group `u` is principal.

The proof combines three results:

* `exists_le_transitionMaps_eq_pow` (`Langlands.Endoscopy.Rigid.GerbeNormGroups`, local class
  field theory): every level `i` of `u` has a level `j ≥ i` of the same order whose transition
  map sends invariant maps to `n`-th powers of invariant maps;
* `exists_le_transitionU_eq_coboundary` (`Langlands.Endoscopy.Rigid.LevelVanishing`, Hilbert 90
  and Kummer theory): from such a `j`, a level `k ≥ i` whose transition map to `u_i` sends every
  locally constant `1`-cocycle to a coboundary;
* `exists_eq_inv_mul_smul_of_transition` (`Langlands.Endoscopy.Rigid.GerbeLevels`,
  compactness): if every level has such a `k`, every continuous `1`-cocycle into `u(K)` is a
  coboundary.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

/-- **Kaletha 2016, Theorem 3.1, first half.** `H¹(Γ, u) = 0`: every continuous crossed
homomorphism `Γ → u(K)` is principal. -/
theorem uFirstCohomologyVanishing : UFirstCohomologyVanishingStatement.{u} := by
  intro F K _ _ _ _ inv hinv c hc hcoc
  have : IsGalois F K := IsSepClosure.isGalois
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : CharZero F := charZero_of_isLocalInvariant hinv
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  exact exists_eq_inv_mul_smul_of_transition
    (fun i => exists_le_transitionU_eq_coboundary exists_pow_eq_of_isSepClosed i
      (exists_le_transitionMaps_eq_pow hinv i)) c hc hcoc

end Langlands.Endoscopy.Rigid
