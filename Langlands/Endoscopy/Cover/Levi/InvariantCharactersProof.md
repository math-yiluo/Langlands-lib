# Integral Weyl invariants and the abelian quotient

`Langlands.Endoscopy.Cover.leviInvariantCharacters` proves
[`LeviInvariantCharactersStatement`](InvariantCharacters.md) in arbitrary
universe `u`. For a connected reductive group $M/F$, its quotient by the
scheme-theoretic derived subgroup exists as a torus. Given any such fppf
quotient $q:M\to A$, any maximal torus $j:S\to M$ and any field extension
$K/F$ splitting $S$, the torus $A_K$ is split. Write $f=q\circ j$. Then
$X_*(f_K)$ is surjective and pullback gives an isomorphism

$$
X^*(A_K) \xrightarrow{\ f_K^*\ } X^*(S_K)^{\Omega(S,M)}.
$$

Here the acting group is `leviWeylGroup K hj`, the image of the normalizer
on characters by inverse precomposition. Both lattices are integral. The
proof derives the identification used in the [statement's source discussion](InvariantCharacters.md)
from group-scheme and lattice results in the Library.

## The quotient and passage to the splitting field

`derivedSubgroupRepresentability` gives a closed immersion $d:D\to M$
whose range functor equals `derivedSubgroup M`. Rewriting along this equality
turns the quotient supplied by `cocenterQuotientExistence` into an
`IsLeviAbelianization`.

For the universal assertion, start again with the supplied $q$. The same
range equality makes it an fppf quotient by $d$.
`DynamicCentralizerCocenterComparison.cocenter_isSplitTorus` uses uniqueness
of fppf quotients to transfer splitness over $K$ to $A_K$.
`connectedReductiveFieldExtensionStatement` and `maximalTorusBaseChange`
keep $M_K$ connected reductive and $j_K$ maximal. The derived subgroup
commutes with field extension by `derivedSubgroup_baseChange_eq_of_field`.
Base change of the quotient and `SubgroupFunctor.range_baseChangeHom`
therefore give the required quotient by $d_K$. This works for arbitrary
splitting extensions, including transcendental ones.

The remaining arguments use `splitCocenterLattices` over $K$. Functoriality
of base change identifies the composite of $j_K$ and $q_K$ with the base
change of `leviTorusMap j q`, so the character map obtained is exactly
`characterLattice.baseChangePullback F K (leviTorusMap j q)`.

## The integral lattice maps over the splitting field

`derivedMaximalTorusProductSurjectivity` gives surjectivity of multiplication
$D_K\times S_K\to M_K$, and `derivedMaximalTorusIntersection` makes the full
intersection $S_K\times_{M_K}D_K$ a torus. The first fact gives surjectivity
of $f_K$ on schemes. The second gives a smooth connected kernel. Applying
`cocenter_cocharacter_surjective_of_product_of_intersection` thus proves
surjectivity on integral cocharacters for the given map.

Choose a root datum $P$ of $j_K$ by `rootDatumExistence`. Apply
`characterLattice.cocenter_coweight_comparison_of_structuralInputs` with
$M_K$ in both group positions, the identity inclusion, $P$ in both datum
positions and zero as the cocharacter. Every root vanishes on zero.
The structural inputs are root datum existence, `derivedSubgroupSemisimple`
and the two product and intersection results above. The comparison gives
injectivity and identifies the image with the characters annihilating
every coroot of $P$. Its integral argument uses finite index of the coroot
span in the cocharacters of a compatible derived torus. An integer-valued
pairing that kills a nonzero multiple of a cocharacter kills the cocharacter
itself. This allows passage to the saturated span without assuming simple
connectedness.

## From the normalizer to the coroot equations

For $\psi\in X^*(A_K)$, the character $f_K^*\psi$ is the restriction of
$\psi\circ q_K$ to $S_K$. Inner conjugation fixes a group character, so
`weylAction_torusCharacterRestrict` gives invariance under every normalizer
point.

Conversely, `IsRootDatumOf` supplies a normalizing point for each reflection
of $P$. By `weylAction_eq`, an invariant character $\chi$ is fixed by each
such reflection. Thus $\langle\chi,\alpha^\vee\rangle\alpha=0$. Evaluating
on $\alpha^\vee$ gives $2\langle\chi,\alpha^\vee\rangle=0$ in $\mathbb Z$,
so the pairing vanishes even when $K$ has characteristic two. The integral
image criterion now gives a preimage of $\chi$.
