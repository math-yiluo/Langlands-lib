import Langlands.Covering.KazhdanPatterson.KPTripleSupportMatrix
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUnique

/-! # Irreducibility from diagonal Jacquet support matrices -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

variable {r : ℕ} {B : BlockShape r}
  {π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε}

/-- Every Jacquet support matrix of the inducing family has zero off-diagonal entries. -/
def KPHasDiagonalSupportMatrices (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (B : BlockShape r)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε) : Prop :=
  ∀ A, IsKPSupportMatrix hn hA K H c D ε B π A → ∀ i j, i ≠ j → A i j = 0

/-- Every support matrix is diagonal if each block has a Jacquet head class absent
from the weak cuspidal support of each earlier block. -/
theorem IsKPSupportMatrix.eq_zero_of_head_avoidance
    {P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε)}
    (hP : IsKPSupportMatrix hn hA K H c D ε B π P)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (v : Fin B.length → KPWeakClass hn K H c D ε)
    (hhead : ∀ i, KPJacquetHeadContains hn hA K H c D ε (π i) (v i))
    (havoid : ∀ i j, j < i → ∀ S, IsKPWeakCuspidalSupport hn hA K H c D ε (π j) S →
      v i ∉ S) :
    ∀ i j, i ≠ j → P i j = 0 := by
  have hlower (i j : Fin B.length) (hji : j < i) : P i j = 0 := by
    by_contra hne
    have hle : P i j ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), P i k :=
      Finset.single_le_sum (fun k _ => Multiset.zero_le (P i k)) (by simp)
    have hsum : ∑ k ∈ Finset.univ.filter (· ≤ j), P i k ≠ 0 := fun h =>
      hne (le_antisymm (h ▸ hle) (Multiset.zero_le _))
    obtain ⟨k, hk, hmem⟩ := Multiset.mem_sum.mp (hP.mem_head i j (hhead i) hsum)
    exact havoid i k ((Finset.mem_filter.mp hk).2.trans_lt hji) _ (hP.1 k)
      (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, hmem⟩)
  let S (i : Fin B.length) := ∑ j, P j i
  have hrow (i : Fin B.length) : ∑ j, P i j = S i :=
    IsKPWeakCuspidalSupport.unique hn hA K H c D ε (hπ i) (hP.2.1 i) (hP.1 i)
  have hdiag := jacquetSupportChunks_eq_diagonal S (fun i j => P j i) (fun _ => rfl) hrow
    (fun i hne => (hne (Finset.sum_eq_zero fun j hj => hlower j i (Finset.mem_filter.mp hj).2)).elim)
  intro i j hij
  simpa [hij.symm] using hdiag j i

variable {hB : 0 < B.length}
  {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {X P Q : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}

/-- Apply the Jacquet multiplicity criterion to a subrepresentation of an induced
product which is also a quotient of the reversed product. -/
theorem KPProductIrreducibilityCriterionFor.of_diagonal
    (hcrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε B.reverse hB (fun i => π i.rev) ω Q)
    (hX : letI := (D r).topology; Nontrivial X.obj)
    (hfin : letI := (D r).topology; X.obj.HasFiniteLength)
    (hsub : letI := (D r).topology; X.obj.IsSubrepresentation P.obj)
    (hquot : letI := (D r).topology; X.obj.IsQuotient Q.obj)
    (hdiag : KPHasDiagonalSupportMatrices hn hA B π) :
    letI := (D r).topology; X.obj.IsIrreducible := by
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  obtain ⟨m', τ', hτ', ⟨e'⟩⟩ := hQ
  let _ := (D r).topology
  exact hcrit r B hB π hπ m m' ω τ τ' hτ hτ' X hX hfin
    (hsub.trans_iso ((ObjectProperty.ι _).mapIso e.symm))
    (hquot.trans_iso ((ObjectProperty.ι _).mapIso e'.symm))
    (hsupport r B hB π hπ m ω τ hτ hdiag).1

/-- A product with diagonal Jacquet support matrices is irreducible if it is
also a product of the reversed family for the same central character. -/
theorem IsKPInducedProduct.isIrreducible_of_reverse_of_diagonal
    (hP : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε B.reverse hB (fun i => π i.rev) ω P)
    (hcrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hdiag : KPHasDiagonalSupportMatrices hn hA B π)
    (hr : 0 < r) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  let _ := (D r).topology
  exact hcrit.of_diagonal hsupport hπ hP hQ (hP.nontrivial hr) hP.hasFiniteLength
    (SmoothRep.isSubrepresentation_self _) (SmoothRep.isQuotient_self _) hdiag

end Langlands.KazhdanPatterson
