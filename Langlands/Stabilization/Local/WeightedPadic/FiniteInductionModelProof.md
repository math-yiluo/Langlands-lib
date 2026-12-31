# Finite-length induction in the zero-parameter chart

`TraceImage.Separation.finiteInductionModel` proves `FiniteInductionModel`.
The construction extends the origin formula of `TwistedInductionProof` to a
finite-length inducing representation and an arbitrary intertwining endomorphism.

## Ordinary induction

Take the ordinary normalized induction furnished by `leviInductionFunctor`.
Its finite length follows from `leviInductionFiniteLength`, and hence it is
admissible by `rationalPointsFiniteLengthAdmissible`. The normalizing half
character on the parabolic factors through the Levi projection because the
radical is unimodular. For the Levi coordinate $m$, the conjugation map on the
radical is `TemperedInduction.ordinaryAd`. Its Haar scaling factor is
$(r(m)/r(1))^2$ by `TemperedInduction.char_ordinaryAd`, where $r$ is the
positive chart root. Taking the positive square root gives the coefficient in
`Covariant`. The semidirect decomposition identifies the two covariance laws in
both directions. Evaluation of the actual smooth induced functions now gives
`SectionModel`. The construction `Induction.smoothFunctionOf` realizes every
covariant function with a uniform open right stabilizer.

## The twisting operator

Write $p(x)=z\alpha(x)$ for the translated twisting automorphism. Define $Bw$
by requiring

$$ (Bw)(p(x))=\omega(x)r(1)A(w(x)). $$

The transformation law for $p$ on parabolic coordinates, invariance of the
root under the Levi automorphism and the intertwining law of $A$ give
covariance. Here the ambient character restricts to the given Levi character
and is trivial on the radical. An open subgroup fixing $w$, intersected with
the kernel of the character and transported by $\alpha$, contains an open
subgroup fixing the new function. Thus the section exists. Evaluation
separates vectors, so the defining identity proves linearity and, using
$p(xg)=p(x)\alpha(g)$, the required twisted intertwining law. Finally,
left translation of $p(x)$ by the Levi point $m$ contributes $r(m)/r(1)$ and
the Levi action, giving the full evaluation formula even when $A$ has a kernel.
