# Character eigenmaps along morphisms of covers

Let \(\Lambda\) be a commutative condensed ring, \(X\) a scheme, and
\(G\) a finite commutative additive group with an additive character
\(\chi\) valued in the global sections of \(\Lambda\). A map
\(h\colon Z\to Y\) of schemes over \(X\) pulls coefficient functions
back. Let \(i\) be a map from a coefficient module on \(X\) to the
direct image of the regular module on \(Y\). If \(h\) intertwines an
action of \(G\) on \(Z\) with maps \(\tau_a\colon Y\to Y\) over \(X\),
and the composite of \(i\) with pullback along \(\tau_a\) is
\(\chi(a)\,i\), then the composite of \(i\) with pullback along \(h\)
satisfies the same eigenrelation for the action on \(Z\). This uses
contravariant functoriality of `condensedPull` and linearity of
composition.

The adjoint of the composite is evaluation of \(i\) at \(h\). If the
adjoint of \(i\) along \(Y\to X\) is an isomorphism, then so is the
adjoint of the composite; this is `coverMap_adjoint_isIso`, obtained
from `isIso_condensedEvaluation_of_adjoint`. The theorem
`condensedEigenmap_comp_cover` takes the intertwining relation, the
eigenrelation for \(i\) and the invertibility of the adjoint of the
composite as hypotheses, and packages them as an eigenmap in the sense
of `CondensedEigenmap`. Invertibility of the adjoint is a hypothesis
there and does not follow from the eigenrelation.

Multiplication of coefficient sections is the lax tensor map of direct
image followed by the image of multiplication on the regular module.
The adjunction unit and composition comparisons express deck pullback
as a monoid morphism for this multiplication. Bilinearity then gives the
product character on the tensor of two eigenmaps. The monoidal adjunction
identifies its adjoint with the tensor of their adjoints, composed with
the pullback tensor comparison and unit multiplication. For two
eigenmaps in the sense of `CondensedEigenmap`, whose adjoints are
isomorphisms by definition, all three maps are isomorphisms. This gives
`condensedEigenmap_tensor`: the product of an eigenmap for \(\chi\) and
an eigenmap for \(\psi\) is an eigenmap for \(\chi\psi\).
