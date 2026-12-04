# Local constituent multisets at Hecke-family endpoints

The module `Langlands.Automorphic.Unramified.FiniteConstituentsHeckeEndpoint`
proves that two isobaric data at Hecke-family Euler endpoints
(`IsobaricData.HasHeckeFamily`) with equal local constituent multisets at a
finite place `v` have families with the same local components at `v`. Here
"the same local components" means equality up to reindexing with
multiplicities (`HeckeFamily.SameFiniteComponentsAt`). The results are
internal helper results, derived from the Library modules named below, and
cite no source of their own. The declarations are in the namespace
`Langlands.Automorphic.Unramified`.

Throughout, `F` is a number field with compact adele quotient, `v` is a finite
place of `F`, and `μ`, `μ'` are families `Fin n → HeckeCharacter F`.

## Results

- `exists_equiv_of_map_univ_val_eq`: let `a : I → X` and `b : J → X` be maps on
  finite types with the same multiset of values. Then there is an equivalence
  `e : I ≃ J` with `a i = b (e i)` for all `i`. For each `x`, comparing the
  multiplicities of `x` shows that the fibers of `a` and `b` over `x` have the
  same cardinality. Choose an equivalence of each pair of fibers
  (`Fintype.equivOfCardEq`) and assemble them with `Equiv.sigmaFiberEquiv` and
  `Equiv.sigmaCongrRight`.
- `isobaricData_eq_of_heckeFamily`: if `D.HasHeckeFamily μ`, then `D` is the
  multiset of the rank-one cuspidal classes `RankOneHecke.cuspidalClass (μ i)`.
  `IsobaricData.HasHeckeFamily.exists_sameEulerPolynomials_rankOne` (module
  `Langlands.Automorphic.Unramified.IsobaricHeckeRankOneRecovery`) enumerates
  the constituents of `D` with attached spectral systems. Outside a finite set,
  the Euler polynomials of their finite sum are those of the finite sum of the
  systems `RankOneHecke.cuspidalSystem (μ i)`. Euler constituent recovery, the
  third component of the proved `cuspidalSpectralRigidity`
  (`CuspidalEulerConstituentRecoveryStatement`), gives a reindexing between the
  enumeration and the family `RankOneHecke.cuspidalClass (μ i)`.
- `sameFiniteComponentsAt_of_localConstituentsAt_eq`: suppose
  `D.HasHeckeFamily μ` and `D'.HasHeckeFamily μ'`, possibly at different
  universes of the attached presentations. If `D` and `D'` have the same local
  constituent multisets at `v`, then `HeckeFamily.SameFiniteComponentsAt μ μ' v`.
  By the previous result both multisets are images of the index type `Fin n`.
  `exists_equiv_of_map_univ_val_eq` gives a reindexing `e` that matches the
  rank-tagged local classes of `RankOneHecke.cuspidalClass (μ i)` and
  `RankOneHecke.cuspidalClass (μ' (e i))`. The private lemmas below turn each
  of these equalities into the equality of the local characters at `v`.

## Rank-one local classes determine local characters

- `rankOne_localFactor_apply`: the local factor at `v` of the twisted constant
  presentation `RankOneHecke.presentation χ` acts on its line `ULift ℂ` by
  multiplication by `χ_v(det g)`
  (`HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det`).
- `finiteComponent_eq_of_rankOne_localFactor_equiv`: an equivalence between the
  local factors of `RankOneHecke.presentation χ` and
  `RankOneHecke.presentation ξ` at `v` forces `χ_v = ξ_v`. Evaluate at a unit
  `a` of the completion through the scalar matrix `g` of size one with
  determinant `a`. The intertwining relation, applied to the nonzero vector `1`,
  gives `χ_v(a) • x = ξ_v(a) • x` for the nonzero image `x` of `1`, so the two
  values agree.
- `finiteComponent_eq_of_rankOne_localClass_eq`: if the rank-one cuspidal
  realizations `RankOneHecke.cuspidal χ` and `RankOneHecke.cuspidal ξ` have the
  same finite local class at `v`, then `χ_v = ξ_v`. The local components of the
  two presentations are supercuspidal, hence irreducible
  (`RankOneHecke.presentation_localComponent_isSupercuspidal`). Then
  `CuspidalOperatorRealization.finiteLocalClass_isoClass` gives an equivalence
  of the two local components. The equivalences `localComponentEquiv` of the
  presentations carry it to an equivalence of the local factors, and the
  previous lemma applies.

The reindexing of an equality of multisets uses `exists_equiv_of_map_univ_eq`. [Reindexing the roots of a character sum](../../Correspondence/CharacterSumConverse.md)
