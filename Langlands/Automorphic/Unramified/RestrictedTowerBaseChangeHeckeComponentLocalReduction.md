# The tower comparison from the adjacent-step comparison: proof

The theorem `restrictedTowerBaseChangeHeckeComponentLocalReduction` in
`Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentLocalReduction`
proves `RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement.{uF, uK, uV, uW}`
for all four universe parameters. Given the adjacent-step comparison
`IsobaricWeakBaseChangeLocalConstituentsStatement.{uK, uK, uV, uW}`, it proves
the restricted tower comparison
`RestrictedTowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}`.
[Statement and provenance](RestrictedTowerBaseChangeHeckeComponentLocalReductionStatement.md)

The proof uses only the adjacent-step hypothesis and proved results of the
Library. The proved results are arithmetic transport of local components, the
Euler constituent recovery in `cuspidalSpectralRigidity`, and the rank-one
realizations of Hecke characters. The route is that of the special places in
the note `notes/harris/restricted-cyclic-inputs-route.md` (items 4 and 5 there),
with the one-step comparison of its items 1 to 3 taken as the hypothesis. The
helper results are in the modules
`Langlands.Automorphic.Unramified.RestrictedTowerLocalConstituents`,
`Langlands.Automorphic.Unramified.FiniteConstituentsArithmeticTransport` and
`Langlands.Automorphic.Unramified.FiniteConstituentsHeckeEndpoint`.

## Endpoint places

Let `T : PrimeCyclicBaseChangeTower F K`, let `v` be a finite place of `F` and
`w` a place of `K` above `v`. `levelPlace T w i` is the restriction of `w` to the
`i`-th level. Two private lemmas compare the endpoint levels with the actual
fields through the specified identifications `T.bottomEquiv : T.level 0 ≃ F`
and `T.topEquiv : T.level (Fin.last T.length) ≃ K`. For a ring isomorphism
`e : A ≃+* B`, `finitePlaceEquiv e` pulls finite places of `B` back to `A`.

- `levelPlace_bottom_eq`: `finitePlaceEquiv T.bottomEquiv.symm` sends
  `levelPlace T w 0` to `v`. The equivalence `T.bottomEquiv` is compatible with
  the two algebra maps to `K`. By `finitePlaceEquiv_under` (module
  `Langlands.Global.AdelicFunctoriality.FinitePlaceEquivUnder`), the pullback
  along `T.bottomEquiv` of the restriction of `w` to `F`, which is `v`, is
  therefore `levelPlace T w 0`. `arithmeticPlace_inverse` identifies
  `finitePlaceEquiv T.bottomEquiv.symm` with the inverse of this pullback.
- `levelPlace_top_eq`: the pullback of `w` along `T.topEquiv` (written
  `finitePlaceEquiv T.topEquiv.symm.symm`) is
  `levelPlace T w (Fin.last T.length)`. This holds by the same compatibility
  lemma, since the restriction of `w` to `K` is `w`.

## Proof of the theorem

Take the data of the conclusion: chains `D`, `D'`, realizations `S`, `S'` with
presentations `P`, `P'`, Hecke families `μ`, `μ'`, the place `v` with its unique
place `w` above it, and the hypothesis that `μ` and `μ'` do not have the same
components at `w`. Assume that the components of `S` and `S'` at `v` are
isomorphic; we derive a contradiction.

1. *Bottom.* The supercuspidal components `P.localComponent v` and
   `P'.localComponent v` are irreducible. By
   `CuspidalOperatorRealization.finiteLocalClass_isoClass`, `S.isoClass` and
   `S'.isoClass` then have the same finite local class at `v`. So the singleton
   isobaric data `IsobaricData.ofCuspidal` of the two classes have the same local
   constituent multiset at `v`.
2. *Transport to the bottom level.* `StartsAtCuspidal` says that `D 0` and `D' 0`
   are the arithmetic pullbacks of these singletons along `T.bottomEquiv`. By
   `IsobaricData.localConstituentsAt_eq_arithmeticComap` and
   `levelPlace_bottom_eq`, `D 0` and `D' 0` have the same local constituent
   multiset at `levelPlace T w 0`.
3. *Up the tower.* `localConstituentsAt_eq_along` applies the adjacent-step
   hypothesis at every step of `T`. It gives equal local constituent multisets of
   `D i` and `D' i` at `levelPlace T w i` for every level `i`, in particular at
   the last level. Unitarity, successive weak base change and the
   supercuspidality hypotheses `IsSupercuspidalAbove` of the two chains are its
   inputs. For a tower of length zero no step is used.
4. *Transport to the top field.* The terminal data `D.terminal` and
   `D'.terminal` are the arithmetic pullbacks of the last-level data along
   `T.topEquiv.symm`. By `IsobaricData.localConstituentsAt_eq_arithmeticComap`
   and `levelPlace_top_eq`, they have the same local constituent multiset at `w`.
5. *Endpoints.* `EndsAtHeckeFamily` says that the terminal data have the Hecke
   families `μ` and `μ'` as Euler endpoints.
   `sameFiniteComponentsAt_of_localConstituentsAt_eq` identifies each terminal
   datum with the multiset of rank-one realizations of its family. It concludes
   `HeckeFamily.SameFiniteComponentsAt μ μ' w`, contradicting the hypothesis.
   Repeated characters in either family are allowed.

The proof does not use the unitary central characters of `S` and `S'`, the
unitarity of the characters `μ i` and `μ' i`, or any property of the
supercuspidal components at `v` beyond irreducibility.
