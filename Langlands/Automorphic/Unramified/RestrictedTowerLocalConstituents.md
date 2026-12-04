# Propagation of local constituent multisets along a prime cyclic tower

The module `Langlands.Automorphic.Unramified.RestrictedTowerLocalConstituents`
restricts a finite place of the top field of a `PrimeCyclicBaseChangeTower` to
every level of the tower. It then propagates equality of local constituent
multisets (`IsobaricData.localConstituentsAt`) from the bottom level to every
level by the adjacent-step comparison
`IsobaricWeakBaseChangeLocalConstituentsStatement`. The results are internal
helper results, derived from the Library modules named below, and cite no
source of their own.

Throughout, `T : PrimeCyclicBaseChangeTower F K`, `v` is a finite place of `F`
and `w : FinitePlacesAbove K v` is a place of `K` above `v`. The declarations
are in the namespace `Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower`.

## Places at the levels

- `levelPlace T w i : FinitePlace (T.level i)` is the restriction
  `w.1.under (𝓞 (T.level i))` of `w` to the `i`-th level.
- `levelPlace_liesOver`: `levelPlace T w i` lies over `v`. Restriction is
  transitive (`Ideal.under_under`), and `w` lies over `v`.
- `levelPlace_step`: suppose `w` is the only place of `K` above `v`. Let
  `i : Fin T.length` and use the step algebra `T.stepAlgebra i`. Then
  `levelPlace T w i.succ` is a place above `levelPlace T w i.castSucc`, and it
  is the only one. It lies above that place by transitivity of restriction.
  For uniqueness, the hypothesis gives `Harris.HasUniquePlaceAbove K v`. By
  `Harris.finitePlacesAbove_subsingleton` (module
  `Langlands.Global.Arithmetic.HarrisUniquePlace`), the intermediate field
  `T.level i.succ` then has at most one place above `v`. Any place above
  `levelPlace T w i.castSucc` lies over `v` by `Ideal.LiesOver.trans`, so it
  equals `levelPlace T w i.succ`.

## Propagation

`localConstituentsAt_eq_along` takes the following hypotheses:

- the adjacent-step comparison
  `IsobaricWeakBaseChangeLocalConstituentsStatement.{uK, uK, uV, uW}`;
- two chains `D`, `D'` that are unitary (`IsobaricChain.IsUnitary`) and
  successive weak base changes (`IsobaricChain.IsSuccessiveWeakBaseChange`);
- a top place `w` that is the only place of `K` above `v`;
- supercuspidality of the two chains above `v`
  (`IsobaricChain.IsSupercuspidalAbove`);
- equality of the local constituent multisets of `D 0` and `D' 0` at
  `levelPlace T w 0`.

It concludes that the local constituent multisets of `D i` and `D' i` agree at
`levelPlace T w i` for every level `i`.

The proof is induction on the level (`Fin.induction`). At the step from
`i.castSucc` to `i.succ`, the field `T.primeCyclic_step i` of the tower gives
the `IsGalois` and `IsCyclic` instances for the adjacent extension. The
comparison is applied to the fields `T.level i.castSucc` and `T.level i.succ`,
both types in the universe `uK`, and to the data `D i.castSucc`, `D' i.castSucc`,
`D i.succ`, `D' i.succ`. The places are `levelPlace T w i.castSucc` and the
unique place above it from `levelPlace_step`. The unitarity and weak base change
hypotheses come from the chains. The supercuspidality hypotheses at the two
places are those of `IsSupercuspidalAbove`, applied with `levelPlace_liesOver`.
For a tower of length zero there are no steps, and the conclusion is the
hypothesis at level `0`.
