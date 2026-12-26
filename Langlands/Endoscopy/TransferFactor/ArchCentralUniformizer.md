# Uniformizer values in the cancellation criterion

Continue with the affine split torus and continuous adelic character of
`ArchCentralFinite`. Write \(\chi_{i,w}:F_w^\times\to\mathbb C^\times\)
for `localCharacter`, the restriction to one finite place in one splitting
coordinate. Put \([z]=z\bmod \mu_\infty\), the quotient homomorphism
`modRoots` by the torsion subgroup of \(\mathbb C^\times\).

`uniformizerClass` is \([\chi_{i,w}(\varpi_w)]\) for the uniformizer
attached to the completion's topological data. `uniformizerClass_eq` permits
any other element of order one for the additive valuation. For \(n>0\)
define `uniformizerProduct` by
\[
 U_i(n)=\prod_{w\mid n}
   [\chi_{i,w}(\varpi_w)]^{\operatorname{ord}_w(n)} .
\]
Here \(\operatorname{ord}_w\) is the normalized additive order from
`CompletionPadic.topologicalData`, positive on uniformizers. In particular
the powers retain the multiplicities at ramified primes.

Assume the embedding is a twisted split component of a connected reductive
group, the character is trivial on principal points and the archimedean
product of multipliers agrees with its positive restriction.
`cancel_iff_uniformizers` then gives
\[
  \mathrm{multiplier}(a)=1 \quad\Longleftrightarrow\quad
  \forall i,\quad U_i(2)=U_i(3)=1.
\]
`uniformizerProduct_eq_one` supplies a sufficient test at either prime.
For each place above it, it suffices to find one uniformizer where the
coordinate character has finite order. The product criterion allows
cancellation between distinct places. Neither criterion identifies the
adelic character for any particular transfer normalization.

## Derivation

This is a consequence of `Dilation.integral_torsion` and
`Dilation.cancel_iff_productAbove`. The single-place insertion of an
integral unit factors through the product of integral units by
`HeckeFunctionalEquation.integralUnitIdeles_mulSingle`. Its character value
is therefore trivial in the quotient. The equality
`FiniteExtension.topologicalData_discreteValuation` identifies the
completion's two presentations of the valuation. For \(x\in F_w^\times\),
the quotient \(x/\varpi_w^{\operatorname{ord}_w(x)}\) has valuation one
in multiplicative notation. Applying the preceding integral unit result
proves `local_class`. Applying this identity to a second uniformizer
gives independence of the choice. Applying it to \(n\) at each place
in the finite product gives `productAbove_class`. Finally a value is
torsion exactly when its class is one, which yields the claimed equivalence.
