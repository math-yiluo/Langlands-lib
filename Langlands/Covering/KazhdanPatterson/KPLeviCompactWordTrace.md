# Tame words in compact test integrals

Fix a KP cover, a finite set $V$ with uniform levels outside it, and a choice
of uniformizers there. Write $A(k)$ for `π.compactOperator k hk hK` on an
adelic unitary representation and $Y_s$ for `π.uniformLetters hV s`.
For a continuous compactly supported test $k$ and a word $l$ in the standard
tests and their adjoints, `π.compactWordOperator` integrates the actual
`tameWordKernel` of $l$ and $k$. The theorem `compactWordOperator_eq` gives

\[
  A(k_l) = \left(\prod_{s\text{ in }l} Y_s\right) A(k)
\]

in list order. The proof uses the same local Haar measures as the kernel.
Continuity of each embedding follows from the local comparison homeomorphism.
`kpCoverStandardTest_uniformizer` identifies the local tests with the ones
using the transported uniformizers. With this identification, the integral
of each letter is its defining Hecke operator. Applying `wordIntegral` to every
vector gives the ordered product formula.

`HasGenuineUnitTail` expresses that $k$ is a restricted tensor with inverse
coefficient character and the exact `kpTraceTailUnit` at every finite place
outside $V$. `of_wordData` derives this from `KPSectionWordData` and an
equality of kernels. Then `fixed` applies `compactOperator_outside` to show
that $A(k)$ takes values in the outside fixed space.

The trace consequences use Mezo's first assumption, rank greater than one,
and the indicated dense realizations by induced sections.

* `compactWordOperator_trace` identifies the trace of $B A(k_l)$ with that
  of $B A(k)$ times the product of the Hecke scalars. Here $B$ is bounded and
  $B A(k)$ is trace class. The proof applies `HasDenseSections.intertwined`.
* `compactWordOperator_leviTerm` assumes a discrete proper inducing family,
  compactness of the adele quotient, the continuous identifications between
  local completions with continuous inverses, and that $A(k)$ is trace class.
  The product formula reduces the claim to `HasDenseSections.leviTerm`,
  giving a `KPLeviTraceTerm` for the genuine block system.
* `compactWordOperator_diffuse` treats countably many families with interval
  twists at every outside place and additive Haar measures on the twist
  spaces. The dense realization and trace class of $B A(k)$ are required
  almost everywhere in each family. The empty-word traces must be integrable
  with summable integrals of their norms. Rewriting under each integral and
  applying `IsUniformOutside.diffuse` gives a `KPDiffuseWordExpansion` at
  any chosen outside place.

These are criteria for individual contributions to a spectral expansion.
They assume the stated trace and convergence conditions on the base test.
