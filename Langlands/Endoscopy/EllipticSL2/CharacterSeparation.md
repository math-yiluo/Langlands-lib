# Recovering a torus function from its character integrals

The elliptic torus in Kaletha's *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, Example 3.37, pp. 74–75, is compact over the local fields
considered here. To pass from equality of its character integrals to equality
of transfers, one needs the following elementary form of Fourier uniqueness.

For an abelian topological group \(G\), `CharactersSeparate G` means that
for each pair of distinct elements some continuous homomorphism
\(G\to\mathbb C^\times\) takes different values at the two elements.
`eq_of_characterIntegral_eq` proves that on a compact Hausdorff group
with this property, continuous complex functions \(g,h\) coincide if
\[
   \int_G g(x)\theta(x)\,dt(x)=\int_G h(x)\theta(x)\,dt(x)
\]
for every such character \(\theta\), with a common Haar measure \(dt\).

First `norm_compactCharacter` evaluates the norm of a character at a maximum
and compares it with the norm at translates of that maximum. Applying the
bound to an element and its inverse shows that the norm is identically one.
The characters therefore form an `IsCharacterFamily` with negation of the
additive index acting by complex conjugation. The displayed equality,
applied to the inverse character and scaled by the inverse total volume,
annuls the Fourier coefficients of \(g-h\) for the probability measure.
The conclusion follows from `eq_zero_of_fourierCoeff_eq_zero` in
`Langlands.Global.RankinSelberg.EqualAnalyticFourierSeries`.

`characterPolynomial_eq` combines uniqueness with the orthogonality calculation
in `CharacterCoefficients`. If \(c(\theta)=\int_G g\,\theta\,dt\) has finite
support, the continuous function \(g\) is exactly
\[
    \frac{1}{dt(G)}\sum_{\theta\in\operatorname{supp}(c)}
       c(\theta)\theta^{-1}.
\]

`charactersSeparate_of_totallyDisconnected` proves separation for compact
Hausdorff totally disconnected abelian groups. Van Dantzig's theorem gives
an open subgroup omitting the quotient of two distinct elements. On the
finite discrete quotient, a character distinguishing that coset from the
identity pulls back to the desired character. For the nonsplit real torus,
`charactersSeparate_realTorus` restricts the complex embedding of the
quadratic algebra to the norm-one units. This gives one continuous
character that is already injective.
