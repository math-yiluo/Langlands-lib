# Matching and the spherical fundamental lemma

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 140–143, uses two maps associated with the same elliptic datum. A test on $G$ transfers to stable orbital integrals on the auxiliary group $\widetilde G'$. A compatible unramified class on $\widetilde G'$ transfers to a class on $G$. The definitions here describe the interaction of the maps in Lemma 3.3.1, at one spectral radius. They separate the local inputs from the argument about linear forms.

## Tests and stable distributions

A `HeckeStage` packages the group, the test and Satake data, a finite set $V$ containing the bad places, and compatibility of the levels with the finite compact subgroup. `Regular` indexes the stable orbital evaluations and `stable` is their linear map. In the application they are the normalized stable orbital integrals at regular classes. They enter on the connected quasisplit side. For a group used only as an ambient triplet no condition on its stable map is needed.

`Stable` and `StableAt` express independence from the choice of representative of these orbital integrals on all tests and at one level respectively. `Spherical` requires that convolution respect this equivalence at each level above $V$. `StableExpansion` combines the analogues of (3.3.1)–(3.3.4) with stability of both sets of components. Its level expansion and its global expansion each have a uniform finite support bound for tests of a fixed Hecke type.

## Transfer inputs

`HeckeMatching X Y` has a linear map `orbital` to the same space of values as `Y.stable`, and unramified data `T` for transfer of classes in the reverse direction. `Matches f g` equates the transferred orbital integrals of $f$ with the stable orbital integrals of $g$. The realization of these two maps with compatible normalizations belongs to global endoscopic transfer. The definitions allow arbitrary linear maps so that the algebraic argument can be used with any such realization.

`RelatedAt` compares the two families by common Frobenius lifts at each place outside $S$ where the embedding is defined. `Lifts` asks for a local lift for every class whose spherical eigenvalues on central elements supported at that place agree with the prescribed auxiliary character there. This local condition matters because global compatibility in `CA` only tests the central character almost everywhere. At a place outside $S$, convolution with a central element in the prescribed subgroup acts on tests by that character, as follows from the inverse character in the definition of `HeckeData.space`.

`AtLevel S` requires the initial set for the auxiliary group and the bad places for the embedding to lie in $S$. It includes two inputs from the Endoscopy programme.

* There must be matching tests at the same level with a uniform auxiliary Hecke bound for each ambient Hecke bound. This is the uniformity used on p. 142, citing [A11, §6] in Arthur's bibliography.
* For a basis multiplier away from $S$, the convolved test must match the original transfer convolved with the Satake pullback. `Pulled` writes the latter action as the finite linear combination of sums over double coset representatives given by `T.pull`, with compact subgroups of volume one. This is the use of the spherical fundamental lemma on p. 141. It is required for one local double coset at a time.

`levelTerm` sums over the fibre of `RelatedAt` as in (3.3.7). `classTerm` sums the finitely supported global coefficients along $q\circ T$, where $q$ may be any quotient of the ambient class set. This is the common operation in (3.3.8) for invariant forms and (3.3.9) for stable forms. It gives zero at labels outside the image.
