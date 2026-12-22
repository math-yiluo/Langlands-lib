# Projection of finite central Haar measure

Fix a trace place of rank $r+1$ with local field $F$, covering degree $n$ and parameter $c$. Write $d$ for `kpCenterDegree (r+1) n c`, $q=n/d$, and $Z$ for the centre of the cover. The scalar coordinate of the projection defines $\pi:Z\to F^\times$. Let $\beta$ multiply a coefficient by the canonical scalar-power lift of a field unit.

Given a Haar measure $\mu$ on $F^\times$, `CoefficientMeasure` requires the restriction of a measure $\nu$ to the image of $\beta$ to equal the pushforward of counting measure on the coefficients times $\mu$. `exists_coefficientMeasure` constructs a Haar measure with this property using the openness of $\beta$ and its properness onto its image.

`FiniteCentreMeasureStatement` asserts that for any such Haar measure,
$$
\pi_*\nu=n\frac{d}{|d|_F}\,(x\mapsto x^q)_*\mu.
$$

## Proof

`scalarProjection_range` uses the scalar centre exponent criterion for the Hilbert pairing to identify the image of $\pi$ with the $q$-th powers. `scalarProjection_centralPower` computes $\pi(\beta(a,x))=x^n$, and `preimage_nthPowers` reconstructs an element over $x^n$ from its coefficient and $x$.

`project_coefficientMeasure` first restricts the pushforward to the open subgroup of $n$-th powers. Projection then forgets the coefficient, producing the factor $n$ since the local field has a primitive $n$-th root. The nested power identity `kpTraceFinitePowerMeasure` gives the remaining factor $d/|d|_F$.

`kpTrace_map_eq_of_restrict` extends this equality to the full target. For two homomorphisms with the same image, left invariance transports proportionality of the pushforwards from an open identity neighbourhood to each translate by an image element. Second countability gives a countable subcover of their union. Both pushforwards are supported on that union, so equality there suffices.
