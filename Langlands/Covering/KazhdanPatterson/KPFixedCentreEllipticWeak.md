# Weak lifting with simultaneous elliptic character values

`KPTraceCoverData.IsWeakLiftWithEllipticValues` requires the same discrete
genuine submodule with the specified central action to lift at cofinitely
many finite places and at $a$, and to have `HasEllipticStarComponent` at
each place in a finite set $Z_0$.

`exists_weakLiftWithEllipticValues` works over a totally complex number
field in rank at least two with the trace cover data, a finite nonzero
invariant quotient measure and compatible identifications of completions
continuous in both directions. The source is cuspidal with trivial
split-centre action, spherical at infinity and has irreducible metic
witnesses at all finite places. Its central character is compatible with
the given covering central character. Assume fixed-centre character lifts
at every finite place, a supercuspidal model at $a$ and essentially
square-integrable models at every place of a nonempty finite set $Z_0$
disjoint from $a$. Then a weak lift with the stated additional properties
exists.

Choose any $b$ in $Z_0$ for the auxiliary support requirement of the trace
formula. `IsFixedCentreTarget.cuspidal` and
`HasCuspidalTarget.selectingCuspPair` supply the selecting test at $a$.
Use `detectingEllipticPair` throughout $Z_0$ and
`detectingLocalPair_of_ne` elsewhere. Applying
`exists_weakLiftElliptic_of_pairs` with prescribed lifting set $\{a\}$
yields the conclusion.

`exists_weakLiftWithEllipticValues_three` takes the three ordinary places
of `KPFixedCentreIrreducibleMeticGlobalLiftStatement` and assumes
`KPIrreducibleMeticLocalComponentLiftStatement`. It obtains the local
targets by `finiteCharacterLifts_of_irreducibleMetic`. The first place
plays the role of $a$ and the other two form $Z_0$. The local existence
theorem and total complexity remain hypotheses. Character nonvanishing
at the second and third places gives no assertion here about a local
lift at either place. Neither uniqueness nor lifting at all finite
places is proved.
