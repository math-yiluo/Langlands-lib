# Equivariant approximation on a disc with extended constants

Let $k$ be a finite field, $k_v/k$ a finite extension and $S$ the spectrum of
$O_v=k_v[[t]]$. In `Langlands.Ngo.Local` the notation `DiscExtension k kv k'`
means the entire ring $R'=O_v\otimes_k k'$. The map `discExtensionMap` is
$b:B=\operatorname{Spec}R'\to S$. The closed immersion `discReduction` of
level $N$ is obtained from the quotient by $(tR')^N$.

`DiscCoverApproximation k kv μ hμ a` expresses the following conclusion
for $T\xrightarrow{\pi}C\to S$, a scheme operation $\mu:W\times_S T\to T$
that preserves $\pi$, and a parameter $a:S\to C$. For every $N_1>0$ there is
$N>N_1$ such that for **all** finite extensions $k'/k$ and all parameters
$a':B\to C$ over $S$ agreeing with $a\circ b$ modulo $t^N$, there exists
an equivariant isomorphism over $B$
$$
B\times_{a',C,\pi}T \simeq B\times_{a\circ b,C,\pi}T.
$$
The right side is the pullback of the original cover to $B$ by the pullback
pasting law. The isomorphism induces the canonical comparison modulo $t^{N_1}$
and at every smaller positive exponent. It restricts compatibly along every
$D\to B$. The `IsAdicCoverIso` index is $N_1-1$ since `FactorsModPow` at
index $j$ tests the power $j+1$. Its tests use all schemes over the relevant
quotient, so this compares the maps on the full thickenings.

`DiscCoverApproximationStatement` asserts this conclusion if $a$ is a
section, $W\to S$ and $\pi$ are finite flat, and the fibre of $\pi$ over
$a$ becomes étale over $k_v((t))$. There is no regularity condition on the
reduction of $a$ or the generic fibre of $a'$. Neither a splitting of $W$
nor any choice of a component of $B$ occurs in the statement. In particular,
when the residue tensor product is a product of fields, the isomorphism
is over the whole base and can also be restricted to each component.

## Origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, printed pp. 38–39
(local setting) and 43–44 (cartesian diagram and Lemma 3.5.2),
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
This is an auxiliary generalization to all such families and operations.
It separates the approximation argument from the invariant theory giving
these properties for the toral family. In this generality no Coxeter number
is needed. The formulation comes from specializing the uniform approximation
for finite flat base maps to the extension of constants, which is finite
free as an $O_v$-module by scalar extension from $k'/k$. The quotient by
$(tR')^N$ realizes the base change of the closed disc of exponent $N$.
The module defines the conclusion and states the generalization.

## Passing from families over the base to underlying schemes

`overFiberOperation` converts an operation $W\otimes T\to T$ in the slice
category over $S$ to a morphism on the pullback using the composite
$T\to C\to S$ as structure map. It pairs the two projections, using the
slice identity to replace that composite by the original structure map.
`overFiberOperation_preserves` composes this pairing with the operation's
invariance equation and uses the second projection identity of the pairing.

`etale_generic_pullback` proves the étaleness needed above whenever the
composite $F\xrightarrow{\eta}S\xrightarrow{a}C$ factors through an open
$U$ over which $\pi$ is étale. This applies with $F$ the generic point, but
the lemma allows arbitrary $F$. It pastes the pullback squares for $a$ and
$\eta$, then cancels the square defining restriction to $U$. The resulting
square exhibits the desired morphism as a base change of $\pi|_U$.
These helpers implement the passage from the operation and regular open of
the family to the inputs of the disc statement.

## Canonical comparison on truncated discs

`isPullback_restrictCover` identifies the cover at a restricted parameter
with the base change of the original cover. Its proof cancels the square
for the original parameter from the square for the composite parameter.
In particular the target of the comparison over the extended disc is a
base change of the cover at $a$.

For $j+1\leq N_1$, restrict the comparison along `discReduction` at
exponent $j+1$. The two parameters there are equal by
`discReduction_eq_of_le`, which uses the quotient map from exponent $N$
to exponent $j+1$. The map from this truncated extended disc to the
original disc factors through its truncation at the same exponent by
`discReduction_factorsModPow`. This follows from the induced map on
quotients and the formula for the image of a principal ideal.

`discReduction_iso_eq` shows that an `IsAdicCoverIso` on that truncated
base through any index $m\geq j$ equals `pullback.congrHom` for the
equality of parameters. The two maps to the base agree because the
isomorphism is over the base. Their projections to $T$ agree by the
reduction condition tested on the identity of the source cover.
The pullback property gives equality of the maps, hence of the
isomorphisms. Taking $m=N_1-1$ applies this to the restricted isomorphism
in `DiscCoverApproximation`.
