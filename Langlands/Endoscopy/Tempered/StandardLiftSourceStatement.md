# Principal twisted character of a tempered standard lift

`Langlands.Endoscopy.Tempered.StandardLiftSourceStatement` works over a
$p$-adic field $F$ with the chosen unitary additive character $\psi$.
Fix a full general linear correspondence `cGL`, a local system $L$, a
classical index $G$ and a proper Levi $M$. Write $D$ for `L.transfer none`.
Assume `TemperedStandardLiftBelow` for degrees below $\deg G$ and ECR1
for every smaller tempered key of this table.

Let $x$ be a tempered key of the ordinary table, with positive standard
degree $n$ occurring among the general linear block sizes of $M$. Suppose
every test on the general linear group of the principal datum has a
matching test. Equip $H=\mathrm{GL}_n(F)$ with its locally compact,
totally disconnected topology and Borel measurable structure. Then
$n<\deg G$. There is a topological group isomorphism $e$ from $H$ to the
general linear group of the datum carrying the pinned inverse transpose
$\theta$ to its twist, and a Haar measure $\mu$ on $H$ carried by $e$ to
its Haar measure.

Use any representative of the tempered restriction of the parameter of
$x$, expressed over the base Weil group via `baseWeilEquiv F` and
`CoTempered.ground`. Let $\pi$ be any realization attached to this
parameter by `IsGLParameterOf` for `cGL`. Then $\pi$ is irreducible,
admissible and equivalent to `standardLiftRep L x e`. Its Whittaker
functionals for the upper unipotent and the character
$u\mapsto\psi(\sum_i u_{i,i+1})$ form a line. For every nonzero sign
in $\mathbf Z/2$, the relation `PrincipalMatch D x e` gives
`IsBlockCharacterSource` for $\pi$.

There is a $\theta$-extension $A$ of $\pi$ with $A^2=1$. It fixes every
Whittaker functional, and **every** equivalence $b$ with the standard
lift satisfies $bA=(D.\mathrm{gl}\ x).\mathrm{extension}\,b$. For every
test $f$ on $H$ there is a value $z$ given by `PrincipalMatch`, which
allows finite linear combinations of matching tests in the chart $e$.
For all such pairs the twisted trace $\operatorname{tr}(\pi_\mu(f)A)$
equals $z$. These trace identities alone determine $A$ among extensions.

This is a derived comparison for the principal case of the block
calculation in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, §§1.4–1.6 (pp. 19, 21–22), §1.10
(pp. 29–30), Lemma 6.3.1 (pp. 106–107) and Appendix D.2 (pp. 181–182).
The lower-degree lift hypothesis supplies the Whittaker normalization
on the table model. Matching the parameter classes identifies other
realizations, and multiplicity one, lower-degree ECR1 and twisted
character independence give the stated comparison. The assertion leaves
composite data and quadratic extensions outside its scope.
