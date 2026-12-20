# Base change of the morphism of stabilizers

`twistedCentralizerBaseChange` proves the compatibility of the comparison
of Ngô §2.1 with arbitrary change of base between the indicated twisted
models. It uses the unique isomorphisms of `KostantBaseChangeCharts` and
the identities of `KostantBaseChangeLaws`.

First, transporting a point fixing the section over a given invariant
again gives a point fixing the corresponding section. This follows from
compatibility with the adjoint action, the invariant and the section.

On a framed test, write both points in split coordinates. Both evaluations
are now given by the same split comparison. The only difference between
the two split test objects is the isomorphism reassociating their maps to
the ground field. Apply `sectionAt_naturality` along this isomorphism, then
use the chart identities to identify the result with the desired evaluation.
For a general test, apply étale locality of equality to restrict to tests
carrying a frame. Naturality of evaluation and of the pullback bijections
reduces the assertion to the framed calculation. No flatness of the change
of base is needed.
