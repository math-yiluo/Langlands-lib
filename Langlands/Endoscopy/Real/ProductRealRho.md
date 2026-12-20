# The scalar centre from a genuine character of the ρ-cover

The canonical central lift in `EllipticRhoCoverCentralProduct` sends a
central Cartan point $z$ to $(z,1)$. The character `rhoCoverCentralCharacter`
in `CartanOccurrenceCentralCharacter` evaluates a character $\eta$ there.
For a genuine character with differential $\lambda$, `centralCharacter_exp`
computes this value whenever $z=\exp Y$ for a logarithm in the Lie algebra
of the Cartan in $⁰G$. With $Y$ also denoting its image in the Cartan,
$$
  \eta(z,1)=\exp\bigl(\lambda(Y)-\rho(Y)\bigr).
$$
The hypotheses include `IsConnectedRealPoints` for the real reductive
group, as used to define the canonical character.

The proof uses the definitions of genuineness and differential from
`DiscreteSeriesCartanCharacterStatement`. By the equation of the cover,
the second coordinate of a lift of a central point has square one.
`centralLift_value` treats $+1$ by equality of lifts and $-1$ by
genuineness. Apply the differential at the identity to the lifted
exponential curve. Its extension by zero takes a nonzero value, so it
comes from a point of the cover. The first coordinate is $z$ and the
second is $\exp\rho(Y)$. The lift calculation now gives the formula by
division.

`ScalarLog` records a coordinate calculation at a single logarithm. In
rank $m=\lfloor N_O/2\rfloor$ the coordinates $c_j$ all exponentiate
to the same scalar $a$. The values of the differential and the half sum
are respectively
$$
  \sum_{i\text{ orthogonal plane}} (k_i/2)\,\epsilon_i c_{p(i)},
  \qquad \sum_{j=0}^{m-1}(j+N_O\bmod 2)c_j.
$$
Here $p$ is injective and each $\epsilon_i$ is a sign. The latter sum
uses the increasing type D or C coordinates of `ProductRealScalar`.
`ScalarLog.value` exponentiates both finite sums. For $a^2=1$ the signs
disappear since $a^{-1}=a$. The sum of the plane half-weights is
`scalarHalf` by `Discrete.scalarHalf_eq`. This proves
`centralCharacter_scalar` for every such test element, allowing either
orientation and empty index sets. The existence of a logarithm with these
coordinates and the identification of a packet character with this
central character are separate hypotheses in applications.
