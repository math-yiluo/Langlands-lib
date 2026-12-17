# The class map over a fixed splitting field

`finiteTorusDuality` proves `FiniteTorusDualityStatement` from its seven
premises. Fix a nonarchimedean local field $F$, a separable closure $K$,
a torus $T$ over $F$ and a finite Galois splitting field $E$ in $K$.
Write $G=\operatorname{Gal}(E/F)$, $\Gamma=\operatorname{Gal}(K/F)$,
$D=X_*(T_E)$ and $N=X_*(T_K)$. The proof uses the same $E$ for every
class and fixed character.

## Extending cocharacters

The map $f\colon D\to N$ extending cocharacters is bijective by
`cocharacterLattice.towerExtension_bijective`. For $h\in\Gamma$ let
$r(h)=h|_E$. The compatibility `AlgEquiv.restrictNormal_commutes` lets
`transportCocharacters` apply `cocharacterLattice.towerExtension_galois`
to obtain $f(r(h)x)=h f(x)$.

The general argument in `transportTorsion` uses the surjectivity of $r$.
For $g\in G$, lift $g$ to $h\in\Gamma$. Then $f(gx)$ and $f(x)$ have
the same image in $N_\Gamma$. Conversely, $f^{-1}(hy)$ and $f^{-1}(y)$
have the same image in $D_G$, as one sees by writing $y=f(x)$. Thus
`Coinvariants.lift` gives maps in both directions. Their composites fix
every representative. Each map preserves annihilation by a nonzero
integer, so they restrict to an isomorphism
$$
q\colon (D_G)_{\mathrm{tors}}\longrightarrow (N_\Gamma)_{\mathrm{tors}}.
$$
For a $\Gamma$-fixed character $\kappa$ of $N$, the same lifting argument
shows that $\chi=\kappa\circ f$ is $G$-fixed. Evaluating on a lift of a
torsion class $\xi$ gives $\chi(\xi)=\kappa(q\xi)$, where both characters
are read through `torsionRestriction`.

## The class map and its value

Put $A=E^\times$, written additively in the tensor representation.
`FiniteInvariantStatement` gives a class $\alpha\in H^2(G,A)$ of invariant
$1/[E:F]$ modulo the integers. Applying `LocalTateClassStatement` with the
finite invariant premise gives `IsTateClass` for $\alpha$. The split
lattice lemmas `latticeRepresentation_free` and `latticeRepresentation_finite`
give the required finite free module over the lifted integers.
`FiniteTensorStatement`, applied to `FreeTensorCupStatement` and
`NormZeroCocycleStatement`, now gives finiteness of $H^1(G,A\otimes D)$
and an isomorphism $e$ from $(D_G)_{\mathrm{tors}}$ to that group.

Let $s$ be the comparison from tensor cohomology to locally constant
cohomology of $T(K)$ supplied by `TorusSplittingStatement`. Finiteness
passes through $s$. Writing the additive groups multiplicatively, the
required class map is
$$
d=q\circ e^{-1}\circ s^{-1}.
$$

Choose a representative $a$ of $\alpha$ by `H2_induction_on`.
`IsGalois.card_aut_eq_finrank` identifies its invariant with $1/|G|$
modulo the integers. For a class $y$, lift $\xi=e^{-1}(s^{-1}y)$ to
$x\in D$. The formula `IsTensorClassMap` for $a$ supplies a tensor
cocycle $z$ representing $e(\xi)$, so $s([z])=y$.

Apply `ExponentialCupStatement` with the norm-zero premise to the
pullback $\chi$ of $\kappa$. It supplies an integral exponential boundary
$b$ and gives `HasCupValue` for $b,z$ with value $\chi(\xi)$. The
evaluation identity above turns this into $\kappa(d(y))$. The comparison
$s$, character $\chi$, boundary $b$ and cocycle $z$ therefore witness
`HasTorusValueOver` for this splitting field. The reduction leaves
comparison between different splitting fields separate.
