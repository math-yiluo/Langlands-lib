# The bottom factor in downward translation

`IsCompactCartanBottomVector Δ η d f` means that the nonzero vector $f$
spans the entire compact Cartan weight space at $η$, that the weight spaces
span the module, and that every occurring weight differs from $η$ by a
sum of roots in $Δ$. For a positive system this forces each negative root
space to kill $f$. A nonzero image would supply a nonempty sum of positive
roots equal to zero, impossible by evaluation on the chamber element.

The purpose of this condition is to isolate the irreducible summand that
can contribute when several finite-dimensional translation factors are
combined. The arguments are consequences of the tensor spectrum and
complete reducibility results in the Library.

* `compactCartanWeightSpace_ne_bot_of_translation` assumes an ordinary
  infinitesimal character at $λ+μ$ on the first factor and a finite
  weight decomposition bounded below by $-μ$ on the second. If the
  generalized central block at the imaginary dominant parameter $λ$ is
  nonzero, the second factor has weight $-μ$. Following
  `CompactCartanShiftSpectrum`, the tensor identity supplies a basis
  weight giving the specified central character. Its positive-root
  displacement must be empty by the trace Casimir comparison in
  `CompactCartanCasimirEigenspace`. This argument allows singular $λ$.
* `exists_complexLieAlgebra_invariant_complement` applies Weyl complete
  reducibility for a finite-dimensional module spanned by Cartan weights.
  The radical is central, hence lies in the complex Cartan by the zero
  root space criterion. Each central element acts diagonally in a Cartan
  weight basis. As in `CompactCartanLowestKTypeTensor`, an equivariant
  projection onto a submodule of the cyclic span of a multiplicity-one
  weight vector acts by a scalar on that vector, hence on the cyclic
  span. This proves `cyclicLieSubmodule_simple_of_weightLine`, which
  allows only zero and the whole cyclic span as invariant subspaces.
* `hasPositiveRootShiftWeights_of_submodule` uses the weight decomposition
  of subquotients with the identity quotient map. The inclusion preserves
  each weight. Thus any submodule disjoint from the cyclic bottom factor
  inherits the bound but lacks the bottom weight. The first result now
  gives `generalizedEigenspace_eq_bot_of_disjoint_bottom`, the vanishing
  of its contribution to the translation.
