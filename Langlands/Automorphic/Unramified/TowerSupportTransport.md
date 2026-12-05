# Supercuspidal supports up a prime cyclic tower from strong cyclic base change

Module `Langlands.Automorphic.Unramified.TowerSupportTransport`, namespace
`Langlands.Automorphic.Unramified.PrimeCyclicBaseChangeTower`.

Let `T` be a prime cyclic tower of `K/F`, `w` the only place of `K` above a finite place `v` of
`F`, `p` the residue characteristic of `w`, and `D`, `D'` chains of isobaric data on `T`
(`T.IsobaricChain`). The module carries local supercuspidal supports from the bottom of the
tower to the top, using clause N′ of `CyclicStrongBaseChangeSupportStatement` at every step.

## Declarations

- `LevelSupport w hp i`: multisets of labels `Σ k, SupercuspidalAutomorphicClass (levelField w
  hp i) (k + 1)`, the supercuspidal supports over the completion of the level `i` at the place
  below `w` (module `TowerPlacesBelow`).
- `HasLevelSupport D w hp i s`: `IsobaricData.HasLocalSupercuspidalSupport` of `D i` at
  `placeBelow w i` with the `p`-adic field `levelField w hp i` and the identity as
  identification, for presentations with factors in a universe `uV`, and supercuspidal classes
  and local representations in the universe `uK` of the levels.
- `hasLevelSupport_succ_of_strongBaseChange`: for
  `hP : CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW}`, a unitary chain `D` of
  successive weak base changes (`IsSuccessiveWeakBaseChange.{uF, uK, uV, uW}`), a step `i`, and a
  map `Ch` on supercuspidal classes for the local step `localStep v w hw hp i` that is certified
  by σ-lifts for every `σ ≠ 1`: a support `s` of `D i` (presentations in `uV`) gives the support
  `s.bind (fun x => Ch x.1 x.2)` of `D (i + 1)` (presentations in `uW`). This is clause N′
  applied to the step `T.level i → T.level (i + 1)`, which is Galois, cyclic and of prime degree
  (`T.primeCyclic_step i`), with local degree equal to the global degree (`localStep_degree`),
  the unique place `placeBelow w (i + 1)` above `placeBelow w i` (`placeBelow_unique`), and the
  identities as identifications of the local fields with the completions.
- `exists_common_hasLevelSupport_last`: for two such chains `D`, `D'` and certified maps `Ch i`
  for all steps, a common support `s₀` of `D 0` and `D' 0` gives a common support of the top
  data `D (Fin.last _)` and `D' (Fin.last _)`. By induction on the levels (`Fin.induction`),
  each step applies the previous item to both chains with the same map `Ch i` and moves the
  presentations of the upper data back to the universe `uV`
  (`HasLocalSupercuspidalSupport.changeUniverse`, module `IsobaricLocalSupportUniverse`).
- `exists_common_hasLevelSupport_zero`: if `D` and `D'` start at the one-constituent data of
  cuspidal realizations `S` and `S'` over `F` (`StartsAtCuspidal`), and presentations `P` of `S`
  (in `uV`) and `P'` of `S'` (in `uW`) have local components at `v` of the same class, then
  `D 0` and `D' 0` have a common support. The bottom data are the pullbacks along
  `e = T.bottomEquiv` of the data of `S` and `S'`, that is, the data of `S.arithmeticComap e`
  and `S'.arithmeticComap e`; their pulled-back presentations have equivalent components at
  `placeBelow w 0 = finitePlaceEquiv e v`
  (`CuspidalSpectralPresentation.arithmeticComap_localComponent_equiv_of_equiv`), so
  `IsobaricData.exists_common_hasLocalSupercuspidalSupport_ofCuspidal` (module
  `CuspidalCommonLocalSupport`) applies.

## Source

J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
formula*, Ann. of Math. Studies 120 (1989), Chapter III, Theorem 5.1 (printed pp. 212–213,
PDF pp. 226–227) supplies the strong lifting input. The transport applies its support form
`CyclicStrongBaseChangeSupportStatement` as the hypothesis `hP` and supplies the maps `Ch`
and their σ-lift certification `hCh`. Source ID `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
[Strong base change on support](CyclicStrongBaseChangeSupportStatement.md),
[certified local maps](../../BaseChange/CertifiedLocalCyclicBaseChangeStatement.md)
