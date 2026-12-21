# Detecting the discrete spectrum from the trace on Hecke fibres

`HeckeDetectionStatement` is a conditional reduction for the exhaustion
part of Arthur, *The Endoscopic Classification of Representations*, §1.5,
Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*, Theorem
2.5.2 and (2.5.1)–(2.5.8), pp. 34–35. The reduction combines
`GroupedDetectionStatement`, `OrdinaryDetectionStatement`,
`HeckePartitionStatement`, `HeckeDiscreteStatement` and
`HeckeLevelsStatement`, each taken as a hypothesis. It addresses the
passage from an identity on tests to a closed span in the Hilbert space.

Fix the ordinary discrete data `D` at a Hecke stage `X` and a map `q`
from its global unramified classes to any set of image labels. At a
finite set of places `S` containing the required bad places, `fibre`
keeps **all** pairs whose imaginary radius and image class are the
specified pair `p`. For an index `i` in this fibre, `selectedSpace` is
the closed span in the canonical quotient Hilbert space of the ordinary
isotypic parts selected by the corresponding infinitesimal and unramified
characters. These are the level selections used by `HeckeDiscrete`.

Assume common archimedean data and norms, the level character and
fullness hypotheses, and trace class of the global compression on each
radius and image class for every Hecke test. Take a family of level
tests satisfying `AllowedTest` for the given symmetries. Require the
cofinal local probability kernel approximation in `ApproximatesLocalKernels`
and that each integrated action has the form $T^*T$ on the full Hilbert
space. For each family member and each pair `p`, take a complete
subspace of each selected space in the fibre. Suppose that the sum
(`HasSum`) of the traces compressed further to these subspaces equals
the trace of `D.operator` on the global fibre for this test. Then the
closed span of all their images in the ambient Hilbert space equals the
canonical discrete spectrum.

The global compression is defined independently using actual isotypic
parts. The partition supplies eventual coverage at large levels, and
the Hecke trace comparison supplies the sum for the full selected spaces.
No separation of individual labels inside the image class is needed.
This criterion leaves the test approximation, the smaller subspaces,
their trace identity and the deduction of packet multiplicities open.
In particular it does not equate the invariant trace formula with the
discrete compression without a separate treatment of the proper terms.
