# Vanishing on an auxiliary Levi with empty rational matching sets

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.4 p. 63 and I.4.11 pp. 95–96, condition (3)
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`),
interpret vanishing for an irrelevant Levi using the constant term of an
auxiliary representative. This formulation does not require an associated
source Levi or an endoscopic transfer map to the Levi.

Use the [auxiliary Levi coordinates](AuxiliaryLevi.md) $W$ and the
[ambient matching equations](MatchingRows.md) with norm data $N$.
`AuxiliaryLevi.ambientRows` consists of the strongly regular lifts $p$
in the auxiliary Levi which remain strongly regular upstairs in the
ambient group and whose ambient projections are strongly regular for
the source over the algebraic closure. `AmbientDensityStatement` asks
for density of this set among the strongly regular lifts in the Levi.
The geometric regularity condition permits an empty set of rational
matches.

`Factors.emptyRestriction` assumes this density and the local constancy
and measure conditions of [regular detection](RegularDetection.md).
Suppose the stable restriction $b$ has the constant-term evaluation
identity at common regular points. Assume also that for every $p$ in
`ambientRows` the ambient rational matching set is empty. Then
`Matching.EmptyRestriction` holds for $b$. Indeed, stable evaluation on
this dense set separates classes by `Stable.eq_of_dense`. At each such
point the evaluation after $b$ is the ambient evaluation, with scalar
one. A member of the finite transversal would belong to the empty
matching set, so the ambient coefficient sum is zero.

`Factors.zeroRestriction` uses [stable descent](StableRestriction.md)
with its stated hypotheses to obtain $b$ and its normalized test
integral formula. Applying the vanishing part of
[row restriction](RowRestriction.md) gives $b\circ U=0$ for every
ambient transfer $U$. The implication from geometric irrelevance to
emptiness of the rational matching sets is a separate input to this
argument.
