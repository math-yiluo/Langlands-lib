# Simultaneous cameral normalizations

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 92, §5.2 and Proposition 5.2.1, introduces the space of
simultaneous equivariant normalizations of the cameral family. The
formulation `Langlands.Ngo.Hitchin.CameralNormalizationStatement` works
for any finite type parameter scheme with the indicated toral data.

Let $X$ be a smooth geometrically connected projective curve of relative
dimension one over a field $k$. Let $A$ be a finite type $k$-scheme. Over
$X$, let $\pi:T\to C$ be finite, flat and surjective, and étale on the
preimage of the chosen regular semisimple open of $C$. A finite étale
group scheme $W/X$ acts on $T$ leaving $\pi$ invariant. A characteristic
parameter $a:A\times_k X\to C$ is a morphism over $X$.

`regularBase` is the open $U\subset A$ where the characteristic is
regular semisimple somewhere on each fibre. The restriction
`regularParameter` is obtained by pulling back the family along the open
immersion and then applying $a$. The theorem
`genericallyRegular_regularParameter` follows by the pullback formula
for the generically regular open. With $a$ the evaluation morphism from
a presentation of the Hitchin base, $U$ is the open $\mathcal A^\heartsuit$
of §5.2.

The statement asserts that the cameral cover of $U\times_k X$, formed
by pulling back $\pi$ along the restricted parameter, is a finite flat
surjective cover of a smooth projective family of geometrically connected
curves, étale over a fibrewise dense open. Its action `cameralAction`
comes from `SchemeAction.invariantPullback`. A `CameralNormalization`
over $S\to U$ is a simultaneous normalization of the base changed cover
with a lift of this action preserving the parameter in $S$. The conditions
are those of `RelativeEquivariantNormalization`.

The moduli assertion asks for a separated finite type map $N\to U$,
bijective on geometric points, with $N$ of finite type over $k$. Its
universal family must admit cartesian pullback along every map into $N$,
and every object over $S\to U$ must have a unique classifying map and
cartesian equivariant identification with that pullback. This is the
fine moduli formulation of the representability assertion. The conditions
on $\pi$ and on the fibres of the curve family allow a reduction to
`RelativeEquivariantNormalizationStatement`.
