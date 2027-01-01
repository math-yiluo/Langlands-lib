# Torus pairing on the inverse boundary

This is the torus calculation underlying James Arthur, *A stable trace
formula II. Global descent formulas*, §5, (5.8)–(5.10), pp. 67–71.
The dualities used there are discussed in R. Kottwitz, *Stable trace
formula: cuspidal tempered terms*, §§3.4–4.4. The compatibility of the
two pairings with connecting maps is an explicit arithmetic hypothesis
here.

Over a number field take a `TorusSequence` $R\xrightarrow{i}T\xrightarrow{p}D$.
All three groups are tori, $i$ is a monomorphism and $p$ represents the
fppf quotient by its image. For a fixed point $\kappa$ of the dual of $R$,
`IsDualBoundary` requires a point $s$ of the dual of $T$ restricting to
$\kappa$ and a cocycle $z$ of the dual of $D$ representing the locally
trivial class $a$. Its pullback is $s-\sigma s$ in additive notation.
Restriction uses the cocharacter map to the algebraic fundamental group.

Given a multiplicative isomorphism $e$ from `TorusAdeleH1 F R` to the
character group of the fixed dual components and a bijection $B$ of the
Hasse kernel of $D$ with the characters of its dual Hasse kernel,
`Adjoint` specifies a normalization. For every fixed geometric adelic
quotient class $b$ of $D$ with boundary $y$ in $R$ and horizontal
connecting class represented by $k$ in the Hasse kernel of $D$, and
every dual boundary $(\kappa,a)$, it requires
$e(y)([\kappa])=B(k)(a)$. This condition concerns the positive
connecting maps. It does not assert the existence of such pairings.

Assume `Adjoint` and `TorusLift` with projected class represented by $k$,
assume `IsDualBoundary` for $(\kappa,a)$, and give $T$ the affine and
locally finite type instances and $D$ the affine instance. Then
`inverse_pairing` gives $e(\nu)([\kappa])=B(k)(a)^{-1}$.
Indeed the cocycle calculation gives $\nu$ over $d^{-1}$. Inverting
the lift and the cocycle gives $\nu^{-1}$ over $d$ by `IsBoundary.inv`.
The horizontal connecting image of $d$ is precisely the projected class,
so adjointness followed by character inversion proves the formula.
