# Constructing the genuine character from the plane weights

Use the coordinate characters $t_j$ of `Cartan.Frame` and let $d=N_O\bmod 2$.
The injection $p$ assigns a coordinate to each orthogonal plane, and the
signs $\epsilon_i$ indicate which characters to invert. `Frame.base`
defines the character
$$
  \psi(b)=\frac{\prod_i t_{p(i)}(b)^{\epsilon_i k_i/2}}
                    {\prod_j t_j(b)^{j+d}}.
$$
The half-weight uses natural division before the orientation sign is
applied. `Frame.lift` is the character $(b,u)\mapsto u\psi(b)$ on the
ρ-cover.

The base character is continuous by the finite product formula.
`isGenuineRhoCoverCharacter_rhoCoverCharacter` gives genuineness of the
lift. The exponential identities for the coordinates, together with the
calculation `Frame.rho` from the indexed positive roots, give the
exponential identity for $\psi$ with differential $\lambda-\rho$.
Here $\lambda$ is `Frame.parameter`. On a θ-stable Cartan with a positive
system, the root spaces have dimension one, so
`isRhoCoverDifferential_rhoCoverCharacter` in `EllipticRhoCoverExpansion`
gives differential $\lambda$ for the lift.

`Frame.central` evaluates the character directly at the canonical lift
$(z,1)$. If every coordinate takes the same scalar value $a(t)$ at $z$
and $a^2=1$, inversion has no effect. The products reduce to the powers
in `scalarCentre` using `Discrete.scalarHalf_eq`. This argument applies
also to scalar points outside the identity component of the Cartan.
`Frame.seed` packages the resulting genuine character and differential
with hypotheses of regularity and absence of a negative Weyl stabilizer.
