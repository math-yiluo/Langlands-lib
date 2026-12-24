# From Jordan pairs to ambient orbital classes

The raw invariant formula of Arthur, *A stable trace formula I. General
expansions*, §2, (2.4) and (2.6), uses rational representatives with
specified semisimple part. In *A stable trace formula II. Global descent
formulas*, §1, (1.4), the semisimple part is fixed by choosing a rational
lift. `InvariantTerm.pairOrbit` constructs the representative of the
ambient orbital class for any Jordan pair with this semisimple part
which meets the levels outside $S$.

The character condition is intrinsic to the semisimple class.
`GlobalCentralTorus.Character.trivial_of_mem_ss` writes a second lift as
a central multiple of a conjugate of the first. A central translation
that fixes the orbit of the second also fixes the first. Indeed, cancel
the central multiple and conjugate the witness back in the height subgroup.
The character is therefore trivial on that translation.

For an invariant term the chosen lift represents exactly the semisimple
orbit of its label by the slice condition. Its local semisimplicity,
together with localization of the unipotent factor and commutation,
gives the Jordan decomposition at every place of $S$. Assume $S$ contains
the archimedean places, the outside levels are hyperspecial and the
semisimple part is bounded outside $S$. The whole element is bounded
there by `ConjugatesOutside.boundedOutside`. Both boundedness assertions
pass to the local groups by `GlobalKGroup.boundedOutside_iff`. These facts
and the character condition construct the rational orbit.
`pairOrbit_semisimple` verifies that its orbital label has the prescribed
semisimple class.
