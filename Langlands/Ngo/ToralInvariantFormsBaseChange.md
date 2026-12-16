# Specialization and evaluation of the basic differentials

Use the full lattice $X$, $V=k\otimes_{\mathbb Z}X$, $S=\operatorname{Sym}_k V$
and $C=S^W$. For any commutative $k$-algebra $B$ and $a:C\to B$ over $k$,
`toralAlgebraAt k P a` is $A=B\otimes_C S$ with `a.toRingHom.toAlgebra` as
its $C$-algebra structure on $B$. `toralFormActionAt` fixes $B$ and acts by
$g((r\otimes f)\otimes v)=(r\otimes g(f))\otimes g(v)$.
`toralInvariantFormsAt` takes the fixed $B$-submodule inside $A\otimes_k V$.
The comparison with $V\otimes_k A$ is `toralFormsComm` with the action
comparison `toralFormsComm_map`. Tensor reassociation identifies the image
of $1\otimes\omega$ with `toralSpecializeForm k P a ω`. Applied to $dF_i$,
this gives `F.differentialAt a i`.

`ToralInvariantFormsBaseChangeStatement` asserts existence of a homogeneous
presentation for a finite reduced based root datum on finite free lattices
under `GoodCharacteristic k b`. For **every** such presentation $F$ it
asserts that the specialized differentials are the images of a $B$-basis
of the fixed submodule, including for nonflat $B$ over $C$. The index set
uses the full rank of $X$, also when the root system is empty.

In a lattice basis $L$, let $q$ denote the inverse of `toralCoordinates k L`
and $p_i$ the polynomial `F.polynomial L i`. The coefficient matrix $M$ of
these forms has entries $1\otimes q(\partial_j p_i)$. Given a $B$-algebra $D$
with compatible $k$-structure and a $k$-algebra map $x:S\to D$ extending $a$
through $B$, `toralLiftEval a x hx` evaluates $r\otimes f$ as $r x(f)$ in $D$.
The pure tensor formulas follow from the definitions. The statement gives
both the entrywise equality after evaluation and

$$
\det((\operatorname{ev}_x M_{ij})_{ij})=(x\circ q)(F.\mathrm{jacobian}\ L).
$$

It places no regularity assumption on $a$ and permits a lift valued in an
extension. In particular the determinant can vanish at a ramified point.

This is an algebraic input for the cameral comparison in Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §§3.7–3.8, pp. 47–49. The
basis assertion is motivated by the splitting of the fixed submodule by
averaging, which persists under arbitrary scalar extension since the Weyl
order is invertible. The coordinate formula comes from specializing the
gradient rows and the determinant formula from functoriality of determinants.
The comparison to Lie algebra coefficients requires separate invariant duality.
