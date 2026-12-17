# Twisting on the characteristic fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.3.2, p. 58,
twists a Higgs pair by a torsor under $J_a$. For any parameter
$a:S\times_B X\to C$ over $X$, `picardAction A a h` is the bifunctor
on groupoids

$$
  \operatorname{Picard}(X,J,a)\times \operatorname{HiggsFiber}(X,a,\chi,h)
  \longrightarrow \operatorname{HiggsFiber}(X,a,\chi,h).
$$

Here $G/X$ and the commutative group scheme $J/C$ are affine over their
bases, $h$ asserts invariance of $\chi:V\to C$, and $A$ supplies the
stabilizer evaluations. No regularity condition on the section $a$ is
needed. Unit and associativity comparisons and compatibility with change
of the test scheme are separate from this bifunctor.

## Objects

For a left $J_a$-torsor $R$ and a pair $P=(E,\phi)$, `twistBundle` uses
`FppfTorsor.twistedTorsorStatement` after base change of the two affine
morphisms. The action `HiggsFiber.action` on $E$ commutes with $G$.
The resulting quotient $q:R\times E\to E'$ uses the diagonal left action,
with inverse stabilizer evaluation on $E$. Since this fixes the field,
`twistPair` descends it uniquely to an equivariant field $\phi'$ on $E'$.
`twist_field` gives $\phi' q=\phi\,\mathrm{pr}_2$.

The proof of `twist_parameter` compares the two sections after pullback
to $R\times E$. Composing the field identity with the coefficient map
and applying `characteristicParameter_fac` on each bundle proves equality
there. Both the projection to $E$ and the map from $E$ to the curve family
are epimorphisms by fppf descent, so the sections agree. This defines
`HiggsFiber.twist` in the same fibre.

## Morphisms

An isomorphism of Higgs pairs intertwines the two centralizer actions by
`action_compatible`. Thus `TwistedTorsor.map` applies to the pair of
isomorphisms, and `map_descend` proves compatibility with the descended
fields. The identity and composition laws for `picardAction` follow from
those on the underlying twisted bundles by faithfulness of forgetting
the field and the equality of characteristic parameters.
