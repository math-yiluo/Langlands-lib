# A common scattering expansion for a finite family of inputs

`SharedScattering` stores the finite expansions for a fixed list $v_r$ of
inputs and a fixed self-Weyl conjugation. `exists_sharedScattering` constructs
it for twisted inducing forms using `TwistedInducedForm.scattering` and a
common upper bound for the finitely many chamber thresholds. Its value at
coefficients $b_r(\lambda)$ is
$$
  \sum_r b_r(\lambda)\sum_j a_{rj}(\lambda)\psi_{rj}(g).
$$
The expansion data $a_{rj}$ and $\psi_{rj}$ are independent of the choice
of $b$. The coefficients $b_r$ are assumed holomorphic throughout the
parameter space for the meromorphic continuation argument.

`SharedScattering.regular` applies linearity of the integral in the common
chamber, where the integrands are integrable. `SharedScattering.meromorphic`
uses the finite intersection of the holomorphy domains indexed by $(r,j)$.
Indexing by the actual summands allows some of the expansions to be empty.

Suppose an induced convolution in a standard expansion is
$T_\omega(\sum_r b_r(\lambda)v_r)$, with $T_\omega$ multiplication by an
automorphic twist. For a Weyl index inducing the prescribed parameter map,
`weylSection_representative` replaces its rational representative by the
fixed one. This uses the square integrability of the convolved section and
independence of the intertwining operator from the representative. The
character transfer identity now identifies the Weyl section in a sufficiently
positive chamber with the displayed sum times $\omega(g)$.
`SharedScattering.on_imaginary` extends the equality to every imaginary
parameter by meromorphic uniqueness in linear coordinates. The finite list
and the decomposition of the convolution are hypotheses of this identity.
