# The pointed branch of a normalized cameral cover

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed p. 49, uses
the normalized cameral cover with its Weyl action in Proposition 3.8.2.
The branch description below relates that action to the inertia
homomorphism of (3.7.3) on p. 47 and the inertia-fixed torus in Proposition
3.9.7 on p. 53.

## The two algebras

Let $R=K[[t]]$, $F=K((t))$ and $\Omega=F^{\mathrm{sep}}$. Let $S$ denote
the ring of polynomial functions on the split toral Lie algebra and $W$
the Weyl group. Given an arc $a:S^W\to R$, `cameralAlgebra a` is
$C=R\otimes_{S^W}S$ with structure map given by $a$. `cameralFunction a`
sends $f$ to $1\otimes f$. The action `cameralAction a` acts on the second
factor. `normalizedCameral a` is the integral closure $B$ of $R$ in
$F\otimes_R C$. For finite $C$ the map `normalizationMap a` pulls functions
back from $C$ to $B$. `normalizedAction a` extends the action on $C$ as
shown by `normalizedAction_map`. The general statement
`NormalizedCover.NormalizationStatement` describes why this integral closure
is the normalization when $C$ is finite free and generically étale.

## Evaluation and descent

Fix a geometric lift $x$ with its orbit homomorphism $\pi:I\to W$ for
$I=\operatorname{Gal}(\Omega/F)$. Put $L=\Omega^{\ker\pi}$ and let $O$ be
the integral closure of $R$ in $L$ (`branchIntegers π`). For a surjective
$R$-algebra map $r:B\to O$, `IsCameralBranch a x h r` asks that it extend
$x$ on the functions from $S$ and that
$$
\sigma(r(z))=r(\pi(\sigma)z).
$$
It further requires every function $\Phi:W\to O$ satisfying
$\sigma(\Phi(w))=\Phi(\pi(\sigma)w)$ to be of the form $w\mapsto r(wz)$
for a unique $z\in B$. Values in $O$ are viewed in $\Omega$ using
`branchValue`. In `IsCameralBranch.ext` the action law makes the function
of translates of $z$ equivariant, so uniqueness shows that agreement on
all translates suffices to identify two normalized functions.

## Statement

`CameralNormalizationStatement` assumes $K$ algebraically closed, a reduced
root datum with finite root system and finite free lattices, a base in good
characteristic, and nonzero image of the root discriminant. It asserts that
$C$ is finite free of rank $|W|$ over $R$ and étale on the generic fibre.
For each lift with its free orbit it asserts the existence of a branch as
above and a surjective $R$-algebra map $s:O\to K$, using the constant term
as the structure map $R\to K$ (`discResidue`). The stabilizer of $s\circ r$
is exactly $\pi(I)$, and every $R$-algebra map $B\to K$ is a Weyl translate
of this one.

This formulation comes from descent of the geometric generic fibre, whose
points are indexed by $W$ via $x$. The inertia action on the indices is
left multiplication by $\pi$, giving one copy of $L$ per orbit after
choosing representatives. Integrality in a finite product is componentwise.
The unique closed point of each branch over the complete geometric disc
explains the stabilizer and transitivity assertions.
