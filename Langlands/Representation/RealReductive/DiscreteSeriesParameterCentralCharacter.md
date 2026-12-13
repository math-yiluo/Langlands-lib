# Central action of a discrete series given by its parameter

For a connected real reductive group, a compact Cartan and a positive system
$\Delta$, `RealReductiveGroup.hasSpecifiedInfinitesimalCharacter_of_isDiscreteSeriesOfParameter`
identifies the action of the enveloping algebra center on the canonical
Harish-Chandra module of a given discrete series of parameter $\lambda$.
When the positive roots of $\lambda$ are $\Delta$, the scalar is the compact
Cartan central character $\chi_\lambda$ defined using $\Delta$.

Compare Knapp, *Representation Theory of Semisimple Groups* (1986),
Theorem 9.20(a), printed p. 310, and Remark (2), p. 311. The theorem here
starts with a representation and its character formula in the Library's
reductive setting. It makes no claim of existence or classification.

## Proof

A compact Cartan makes the zero group the full group and the split Lie
component trivial. Thus the representation is unitary on the full group,
and it is admissible by irreducibility and unitarity. The irreducible
admissible character theorem gives a scalar central action $\psi$ on its
Harish-Chandra module.

`fullSliceCharacterPairingLinear` integrates a manifold test function times
the regular character against the transported measure. Integrability of
the products gives additivity, and a constant factors out of the integral.
Changing variables along the full-slice equivalence identifies this
functional with the trace of the integrated action. The trace theorem
`hasDistributionCentralCharacter_of_trace` then computes its value on a
left differentiated test as $\psi(z)$ times the original pairing, with $z$
transported to the exponential chart.

Locally on the regular set choose a smooth test representative of the
character. The left differential operator preserves the support condition
needed for the local pairing. Applying the local pairing theorem to the
continuous function $\psi(z)\Theta$ gives the pointwise right derivative
of the representative. At a regular compact Cartan point the representative
is locally conjugation invariant, and `DiscreteSeriesRadialCharacter`
computes the same derivative as $\chi_\lambda(z)\Theta$. The compact
Cartan nonvanishing theorem supplies such a point where $\Theta$ is nonzero.
Cancellation gives equality for every $z$.
