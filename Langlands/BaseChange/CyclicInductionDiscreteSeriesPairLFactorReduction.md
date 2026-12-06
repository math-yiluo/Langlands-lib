# Pair L-functions of discrete-series κ-lifts

`cyclicInductionDiscreteSeriesPairLFactor_of_inputs` gives the
Rankin–Selberg polynomial identity of Henniart–Herb, *Automorphic
Induction for GL(n) (over Local Nonarchimedean Fields)* (1995), §8.1(B),
from cuspidal weak-induction globalization and temperedness of the
specified lifts. The two inputs are
`CyclicInductionDiscreteSeriesWeakInductionGlobalizationStatement`
and `CyclicInductionDiscreteSeriesTemperedStatement`. Each is used
at the representation universes of both lifts.

The proof globalizes the cyclic extension to a single pair of number
fields. The tensor product of the upper field with the distinguished
lower completion is a field, so there is a unique place above the
distinguished lower place. The cuspidal
weak-induction globalization provides two pairs of cuspidal
presentations on these number fields. The completion identification
intertwines the global and local generators. The global gamma
comparison uses the inverse generator because its conjugate
presentations are defined by inverse pullback. Their upper local
components therefore pull back by the powers of the local generator
specified in the L-identity.

The gamma comparison yields equality of meromorphic orders at the
distinguished place. The two lower local components are tempered by
the temperedness input. The upper components are tempered because
they are square-integrable or pullbacks of square-integrable
representations by continuous group automorphisms. The tempered
Euler comparison separates the forward and dual root regions and
gives the equality of forward polynomials on the completions.

The field isomorphisms pull back the polynomial certificates,
additive characters and Haar measures to the given local fields.
All the upper pairs use the same local additive character and
Haar measure from the standard global normalization.
The exponent in the polynomial substitution is the inertia degree
at the upper place. Invariance of residue cardinality under the
completion identifications gives the required relation between the
two residue cardinalities. This applies to ramified extensions and
to different ranks for the two lifts.
