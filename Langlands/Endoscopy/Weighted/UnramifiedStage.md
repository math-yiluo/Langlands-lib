# Finite unramified fields for prime descent

`PrimeDescent.UnramifiedStage F` is a finite Galois intermediate field
$K$ of a separable closure of the nonarchimedean local field $F$, with
arithmetic unramifiedness. We use the spectral valuation and topology.
The unramifiedness criterion places $K$ in the inertia fixed field.
The finite unramified Frobenius generates $\operatorname{Gal}(K/F)$,
and the residue field has cardinality $q_F^{[K:F]}$ by the spectral
residue formula. For nonzero elements of $F$ the unit order formula
multiplies normalized orders by the ramification factor, here one.
The order of zero is infinite in both fields. This proves `ord`.

The choice `atIndex F m ℓ` combines the existence of unramified extensions
of prescribed positive degree with the exponent in `PrimeDegree`.
When $m>0$ and $\ell$ is a prime greater than $m$, we use degree
$\ell^{2\varphi(m)}$. At every other index we use degree one.
Thus `congruence` holds at **all** indices by `degree_modEq` and the
trivial degree-one case. For fixed positive $m$, eventually every prime
index exceeds $m$. Substitution gives `eventual_finrank` and
`eventual_residue`, so any subsequent count that needs the prescribed
residue size may discard the exceptional indices.
