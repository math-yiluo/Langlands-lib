# Complex-place parameters read in the coordinate of an embedding

This module supplies the orientation bookkeeping for complex-place parameters
and carries a parameter of the terminal datum of a chain down a prime cyclic
tower. Its main result is
`PrimeCyclicBaseChangeTower.IsobaricChain.hasComplexPlaceParameter_start`, used
in the proof of `Proposition48AuxiliaryChildComplexParametersStatement`
(module `Langlands.Global.Arithmetic.HarrisProposition48ChildComplexParametersProof`).

## Reading coordinates

At a complex place `x` of a number field, the Library reads parameters in the
coordinate of the selected embedding `x.embedding`
(`HeckeCharacter.HasComplexPlaceParameter`, the place actions of automorphic
realizations). A place `mk τ` has two embeddings, `τ` and its conjugate.

- `ComplexPlaceReading.readParameter τ d` and `readParameters τ ds` read a
  block, or a list of blocks, given in the coordinate of `τ`, in the selected
  coordinate of `mk τ`. The block is unchanged when `(mk τ).embedding = τ` and
  replaced by `ComplexCharacterData.conj` otherwise.
- `readParameter_readParameter`: reading twice is the identity, because
  conjugation of character data is an involution (`conj_comp_conj`,
  `map_conj_map_conj`). `readParameters_ofFn` reads a list blockwise, and
  `readParameters_of_embedding_eq` says nothing changes when `τ` is the selected
  embedding.
- `embedding_mk_eq_or`: the selected embedding of `mk τ` is `τ` or its
  conjugate (Mathlib's `InfinitePlace.mk_eq_iff`).
- `comp_embedding_iff`: for `f : K →+* L` and `τ : L →+* ℂ` with `τ ∘ f`
  nonreal, the selected embedding of `mk τ` restricts along `f` to the selected
  embedding of `mk (τ ∘ f)` exactly when the two "is selected" conditions for
  `τ` and `τ ∘ f` are both true or both false. The proof checks the four cases
  of `embedding_mk_eq_or`. It uses that conjugation commutes with composition
  (`ComplexEmbedding.conjugate_comp`) and that `τ ∘ f` differs from its conjugate.

## Uniform transport rules

Each of the following rules is a case of `comp_embedding_iff`, for the
inclusion of fields or for a field isomorphism.

- `embedding_comp_eq_iff` and `complexPlaceParameterTransport_readParameters`:
  for a place `w = mk τ` of `E` above a complex place `v` of `F`, the
  transport `complexPlaceParameterTransport v w` takes a list read in
  `τ ∘ (F → E)` to the same list read in `τ`. The place `v` is `mk (τ ∘ (F → E))`
  by `InfinitePlace.LiesOver.comap_eq`.
- `positiveRank_hasComplexPlaceParameter_arithmeticComap` and
  `isobaric_hasComplexPlaceParameter_arithmeticComap`: arithmetic pullback
  along `e : K ≃+* L` carries complex-place parameters. For one cuspidal class
  this is `ComplexPlaceArithmeticTransport.cuspidal_hasComplexPlaceParameter_arithmeticComap`
  applied to a representative. For isobaric data the constituents are pulled
  back one at a time. The aggregate list is mapped by `parameterList`, which
  preserves permutations and concatenations (`perm_parameterList`,
  `parameterList_flatten_ofFn`).
- `isAligned_iff`, `parameterList_readParameters`, `parameter_readParameter`:
  `IsAligned e w` for `w = mk τ` is the case `f = e` of `comp_embedding_iff`.
  Hence `parameterList e w` and `parameter e w` take a reading in `τ` to the
  reading in `τ ∘ e`.
- `isobaric_hasComplexPlaceParameter_arithmeticComap_read`: if isobaric data
  `D` over `L` have at `mk τ` the list `ds` read in `τ`, then `D` pulled back
  along `e` has at `mk (τ ∘ e)` the list `ds` read in `τ ∘ e`.
  `heckeCharacter_hasComplexPlaceParameter_comap_read` is the same rule for a
  Hecke character pulled back along `e`, from
  `ComplexPlaceArithmeticTransport.hasComplexPlaceParameter_comap`.
- `hasComplexPlaceParameter_comp_ideleClassNorm_read`: if `μ` has at the place
  of `τ ∘ (K → L)` the block `d` read in that embedding, then `μ ∘ N_{L/K}` has
  at `mk τ` the block `d` read in `τ`. This rewrites
  `hasComplexPlaceParameter_comp_ideleClassNorm`, whose `normParameter` has the
  same orientation condition as the transport above.

`IsobaricData.arithmeticComap_arithmeticComap` and
`IsobaricData.arithmeticComap_refl` compose and cancel arithmetic pullbacks of
isobaric data. They follow from the corresponding facts for
`PositiveRankCuspidalClass.arithmeticComap`.

## Descent along a chain

`PrimeCyclicBaseChangeTower.IsobaricChain.hasComplexPlaceParameter_start`
takes the following data, all fields being in `Type`:

- a totally complex base `F` and a prime cyclic tower `T` from `F` to `K`;
- the totally complex complex-place compatibility
  `CyclicWeakBaseChangeComplexPlaceTCStatement.{0, 0, uV, uV}`;
- a unitary chain `D` of successive weak base changes along `T`, starting at
  `DF`.

Suppose the terminal datum `D.terminal` over `K` has at the place `u = mk ψ`
the list `ds` read in `ψ`. Then `DF` has at the place `v = mk (ψ ∘ (F → K))`
the list `ds` read in `ψ ∘ (F → K)`.

Let `τ i` be `ψ` restricted to level `i`, and `x i = mk (τ i)`. Every level is
totally complex (`isTotallyComplex_of_algebra`). Downward induction
(`Fin.reverseInduction`) shows that level `i` has the list `ds` read in `τ i`
at `x i`.

- At the top, `D.terminal` is the last level pulled back along
  `topEquiv.symm`. Pulling back along `topEquiv` cancels this and
  reads the list in `ψ ∘ topEquiv = τ (last)`.
- At a step, the third (isobaric) clause of
  `CyclicWeakBaseChangeComplexPlaceTCStatement` is applied to the two unitary
  levels, with the step's Galois, cyclic and prime-degree data
  (`PrimeCyclicBaseChangeTower.primeCyclic_step`). The place `x (i + 1)` lies
  over `x i` because `τ (i + 1)` restricts to `τ i`. The transport rule above
  turns the upper reading into the lower one.
- At the bottom, `D 0` is `DF` pulled back along `bottomEquiv`. Pulling back
  along `bottomEquiv.symm` cancels this. Since
  `τ 0 ∘ bottomEquiv.symm = ψ ∘ (F → K)` (`algebraMap_bottomEquiv`), this
  gives the list read in `ψ ∘ (F → K)`.

## Sources

The compatibility premise `CyclicWeakBaseChangeComplexPlaceTCStatement` is
stated in `Langlands/Automorphic/Unramified/CyclicWeakBaseChangeComplexPlaceStatement.lean`.
Its page cites J. Arthur and L. Clozel, *Simple Algebras, Base Change, and
the Advanced Theory of the Trace Formula* (1989),
`arthur-clozel-1989-base-change`, Chapter III: Theorem 5.1, printed p. 212,
and Definition 4.1 with Theorem 4.2(c), printed p. 202. The isobaric clause
used here is the Library's parameter-list form of that compatibility.
The orientation bookkeeping is internal to the Library. It rests on an
elementary fact: in the selected coordinates, a field embedding induces on
completions at complex places either the identity of `ℂ` or complex
conjugation.
