# From a local centralizer to rational adjoint spectra

`HasEllipticCentralizer.spectrum` applies `torusSpectrum` over $K$.
The schematic image $T$ of the centralizer in the adjoint quotient is
a torus by `IsTorus.isTorus_schematicImage`. Restrict the descended
adjoint representation `IsAdjointQuotient.adjointDesc` to $T$.
Pulling it back along $C\to T$ recovers the action on $\mathfrak h$ by
`SchematicImage.projection_inclusion` and `IsAdjointQuotient.comp_adjointDesc`.
The hypothesis of anisotropy concerns precisely $T$.

`hasEllipticSpectrum_of_extension` works with any Lie algebra isomorphism
$e:K\otimes_k\mathfrak g(k)\to\mathfrak h(K)$. It transports
semisimplicity back through this isomorphism.
By `Lie.AdBaseChange.ad_one_tmul` the transported operator
is the scalar extension of $\operatorname{ad}X$, so
`Langlands.Algebra.isSemisimple_of_baseChange` applies.

If $Y$ commutes with $X$ then $e(1\otimes Y)$ commutes with
$e(1\otimes X)$. A nonzero eigenvector $Z$ for $\operatorname{ad}Y$
gives an eigenvector $e(1\otimes Z)$ with the extended eigenvalue.
Faithful flatness preserves its nonvanishing. The extended eigenvalue
is zero by the torus argument, so injectivity of $k\to K$ finishes
the proof.

For `ellipticDescent`, fix a nonzero summand at $g,X$.
By naturality of the adjoint action its projection is the conjugate
of the extension of $X$ by $\pi_*(g^{-1})$. Compose scalar extension
with this conjugation and the prescribed local isomorphism.
The composite preserves brackets by `Lie.adjoint_lie` and the support
hypothesis gives the elliptic centralizer required for descent.
