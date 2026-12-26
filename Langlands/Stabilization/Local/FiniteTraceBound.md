# Traces on the finite factors of the epsilon tensor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, pp. 1232–1233, reduce (4) to the local estimates (5)–(8).
`FiniteTraceBound.Statement` gives the nonarchimedean part of this
reduction, using `PadicTraceBound.Statement` and `EpsilonBound.Statement`.

First, for a fixed local input the trace of the compact constant term
has a single bound for every imaginary twist and every `Unitary` whose
underlying representation is irreducible. The trace here is the Fourier
series on the almost compact quotient, so the assertion includes the
passage from a compact representative to this quotient. The uniform
dimension bound used in (6) is the rational point theorem in
`Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof`.

For the finite places of a common adelic Levi, take a pure tensor with
local entries \(f_i\) as in `FiniteEpsilon.Family`. At a tuple of heights
\(x\), `term` is the tensor product of the traces of the individual
height components, each multiplied by its imaginary phase. For both
`Family.constants` and `Family.total` on the given input, the sum of
these linear forms over \(x\) converges unconditionally in \(\mathbb C\),
hence absolutely. Its respective values are

\[
 \prod_i I_i(f_{i,\tilde M}),\qquad
 \sum_i I_i(\epsilon_{\tilde M}(f_i))
              \prod_{j\ne i} I_j(f_{j,\tilde M}),
\]

where \(I_i\) uses the local representation and twist. These are the
finite factors for a distinguished infinite place and for the sum over
distinguished finite places, respectively. A common constant bounds
both expressions independently of all local parameters and of the
representations in the prescribed families.

`Conditions` requires irreducibility of the underlying representations,
cuspidality of the epsilon classes, the central character and level
reduction of `EpsilonBound`, and Schwartz decay for the chosen
representatives. There is no assertion here that the global spectrum
satisfies those conditions or that an adelic trace factors locally.
