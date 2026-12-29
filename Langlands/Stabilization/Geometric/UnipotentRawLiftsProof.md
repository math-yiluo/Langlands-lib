# Measured rational unipotent lifts of the elliptic vector

`unipotentRawLifts` proves `UnipotentRawLiftsStatement` by normalizing
individual rational representatives before assembling the expansion.

## Transport of the measure

For a rational representative $p$ over a unipotent label, `unipotentClass`
provides a representative $b$ with semisimple part $1$ and element
$s^{-1}x$ in the indicated component. The two basis labels agree, so
injectivity of the orbital indexing gives equality of the orbital classes.
With the bounded outside character condition, `rationalUnipotentRatio`
provides a height-domain point above $s^{-1}x$ and a measure there with
the original underlying measure and orbital ratio. Localizing the equality
of tagged rational points identifies this height-domain point with that
of $b$. The lemma `transportRatio` first identifies the component indices,
then the points in the common domain. This allows the measure and its
ratio law to be used at $b$ while retaining heterogeneous equality of the
underlying measures.

The scalar formula of `unipotentRawProjection` now evaluates the same
elliptic coefficient on both representatives. The ratio is the same unit
on both sides, so cancellation gives equality of the two raw scalars.

## Choice and expansion

For each member of the prescribed indexing, pull its class back along
the equivalence of `unipotentLabelEquivalence`. At the resulting elliptic
unipotent label the projection criterion supplies a measured representative.
Apply the preceding normalization. The new representative still has that
label and so has the prescribed unipotent factor class. Its Jordan
decomposition with semisimple part $1$ shows that its element is unipotent.
The lemma `pureLifts` chooses these representatives, measures and ratios
simultaneously.

Finally, fix a stable part containing an identity class and a family
of coefficients $c$.
By `unipotentMeasureCoordinates`, the elliptic vector agrees on every test
with the sum of the chosen orbital integrals weighted by $c$ if and only
if their projected coordinates agree on the unipotent range.
By `unipotentRawProjection` this last equality holds exactly when each
$c(x)$ is the raw scalar of the chosen representative with its chosen
quotient measure.
