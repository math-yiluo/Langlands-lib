import Langlands.Endoscopy.Weighted.GradedJacobsonMorozov
import Langlands.Endoscopy.Weighted.GradedTripleProjection
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.Endoscopy.Weighted.WaldspurgerCorootLength
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Lie.AdRangeBaseChange

/-! # Proof of graded Jacobson–Morozov over a finite field

`gradedTriple_of_ad_sq_range` reduces `GradedJacobsonMorozovStatement` to two facts about a
nonzero element `X` of the Lie algebra contracted by a cocharacter: `(ad X)^n = 0` for some `n`
with `n + 1 < p` (`ContractedAdNilpotence.exists_ad_pow_eq_zero_of_contracted`), and
`X ∈ range (ad X)^2` (`mem_range_ad_sq_of_baseChange`), proved over a separably closed extension
through the Killing form of a split maximal torus and descended.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

open Langlands.GroupScheme.Lie

set_option maxRecDepth 8192

/-- **Range of the square of a nilpotent adjoint map.** Let `G` be an affine group of finite type
over `k` whose base change to a separably closed extension `K` is connected reductive of split
rank at most `N`, with `WaldspurgerGood N (char k)`. An element `X` contracted by a cocharacter
with `(ad X)^n = 0` for some `n < char k` lies in the range of `(ad X)^2`. -/
theorem mem_range_ad_sq_of_baseChange {k : Type u} [Field k] (K : Type u) [Field K]
    [Algebra k K] [IsSepClosed K] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    {N : ℕ} (hN : WaldspurgerGood N (ringChar k))
    (hrank : splitRank ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {X : Additive (lieKernel G k)}
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) {n : ℕ}
    (hn : LieAlgebra.ad k _ X ^ n = 0) (hnp : n < ringChar k) :
    X ∈ LinearMap.range (LieAlgebra.ad k _ X ^ 2) := by
  obtain ⟨T, i, J, P, hJ, hT, hi, hP, hred, hfree, hfin, hrk, hXK⟩ :=
    ContractedAdNilpotence.exists_rootDatum_of_baseChange K hGK hrank ν hX
  have : Fintype J := Fintype.ofFinite J
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom :=
    hGK.isAffineHom
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := hGK.smooth
  have hchar : ringChar k = ringChar K := Algebra.ringChar_eq k K
  rw [hchar] at hN hnp
  have hXK' : AdBaseChange.baseChangeVector K X ∈ ⨆ r : J, weightSpace i (P.root r) := by
    rw [AdBaseChange.baseChangeVector_eq_kernelFieldExtension]
    exact hXK
  apply AdBaseChange.mem_range_ad_pow_of_baseChangeVector K
  exact SplitKillingForm.mem_range_ad_sq hGK hT i hi P hP
    (fun r => WaldspurgerCorootLength.intCast_corootForm_coroot_ne_zero hN P hrk r) hXK'
    (AdBaseChange.ad_baseChangeVector_pow_eq_zero K hn) hnp

/-- **Graded Jacobson–Morozov** (Waldspurger, *Endoscopie et changement de caractéristique*,
Lemme 2.9.1). -/
theorem gradedJacobsonMorozov : GradedJacobsonMorozovStatement.{u} := by
  intro k _ _ G _ hG N hN hrank m _ _ a r X hX hne hν
  obtain ⟨ν, hν⟩ := hν
  have : LocallyOfFiniteType G.X.hom := by
    have := hG.smooth
    infer_instance
  obtain ⟨n, hn, hnp⟩ :=
    ContractedAdNilpotence.exists_ad_pow_eq_zero_of_contracted k hG hN hrank ν hν hne
  exact gradedTriple_of_ad_sq_range a r hX hne hn hnp
    (mem_range_ad_sq_of_baseChange (AlgebraicClosure k) hG.baseChange_toAlgebraicClosure hN hrank
      ν hν hn (by omega))

end Langlands.Endoscopy.Weighted.GradedNilpotent
