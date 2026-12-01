# Proof of the reduction of the residual spectrum constituents to the cuspidal support

The module `Langlands.Automorphic.GeneralLinearResidualSpehConstituentReductionProof` proves
`GeneralLinearResidualSpehConstituentReductionStatement.{uV}` as
`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearResidualSpehConstituentReduction`.
It uses two lemmas.

## `IsCanonicalL2SummandRealization.exists_localIntertwining`

Let `(Q, j)` realize `P` (`IsCanonicalL2SummandRealization P Q j`), let `v` be a finite place
and `ρ` a representation of `GL_{r+1}(F_v)`. An injective intertwining map `f` from `ρ` to
`Q.subquotient.localRepresentation v` gives the injective intertwining map `j ∘ f` from `ρ`
to `canonicalL2LocalAction F r v`, with all values in `P`.

- The linear map is `j ∘ₗ f.toLinearMap`. It is injective as a composite of injective maps.
- It intertwines: `f (ρ g x) = Q.subquotient.localRepresentation v g (f x)` by the
  intertwining property of `f`, and `j` turns the local action on `Q` into
  `canonicalL2LocalAction F r v g` by the fifth condition of the realization. The two equations
  are chained with `congrArg j` and `Eq.trans`.
- `j (f x)` is in the range of `j`, hence in its topological closure, which is `P` by the
  fourth condition.

## `IsCanonicalL2SummandRealization.isResidualSpehLocalConstituent`

If `(Q, j)` realizes `P` and `Q` is a finite induced constituent of the twists
`Q₀.heckeDeterminantTwist (spehBlockCharacter F m i)`, `i : Fin m`, then
`IsResidualSpehLocalConstituent P hmd Q₀ h` holds. Destructuring
`IsFiniteInducedConstituent` gives the representations `A v`, the finite set `E`, the
subquotient property at every finite place, the spherical vectors outside `E` and the injective
maps into the local restrictions of `Q`. For `v ∉ E` the witness is `A v`. The first two
properties are taken over unchanged, and the third comes from the previous lemma.

`IsFiniteInducedConstituent` is applied to the block ranks `m := fun _ => d`, so its
subquotient condition contains the block sizes as redexes `(fun _ => d) i`, inside the
dependent types of the induced representation. Comparing that condition with the one in
`IsResidualSpehLocalConstituent` exhausts Lean's unifier. The proof therefore applies
`beta_reduce` to the destructured subquotient hypothesis first. After that the two conditions
agree syntactically.

## Main theorem

`generalLinearResidualSpehConstituentReduction` assumes
`GeneralLinearCanonicalSummandRealizationStatement` and
`GeneralLinearResidualSpehCuspidalSupportStatement.{uV}`. Given `F`, `r` and a noncuspidal
irreducible closed invariant subspace `P`, the first premise provides a realization `(Q, j)` of
`P`. The second, applied to that realization, provides `m`, `d`, `hmd`, `S`, `Q₀`, `h`, the
inequality `1 < m`, the triviality of `S` on the split centre, and the finite induced
constituent property of `Q`. The first four data and the two properties are passed to
`GeneralLinearResidualSpehConstituentStatement.{uV}` unchanged. The last component is
`IsCanonicalL2SummandRealization.isResidualSpehLocalConstituent`.

The module sets `backward.isDefEq.respectTransparency false`, as
`GeneralLinearDiscreteCuspidalHeckeIsolationReduction` does. It repeats the private local
instances of the statement modules: affineness and local finite type of `GL_n`, and the
additive group structures of the spaces of automorphic functions and of operator realizations.
The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
