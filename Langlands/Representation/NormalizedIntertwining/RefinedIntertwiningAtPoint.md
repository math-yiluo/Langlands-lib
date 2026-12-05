# Refining the blocks of a normalized intertwining operator

Let \(F\) be a p-adic field with its canonical topology. Fix a unitary additive
character \(\psi\) and a Haar measure \(\nu\) self-dual for \(\psi\). Let
\(B\) be a block shape for \(\mathrm{GL}_N(F)\) and let \(S_i\) refine its
\(i\)-th block. Suppose each irreducible admissible block \(\pi_i\) is
isomorphic to the normalized parabolic product of irreducible admissible
\(\delta_{i,j}[v_{i,j}]\), with \(v_{i,j}\) real. The bracket denotes twisting
by the given power of the absolute determinant.

The family \(D\) on \(B.\mathrm{flatten}(S)\) lists the \(\delta_{i,j}\) in
consecutive order using `Parabolic.flattenedSmoothFamily`. If
\(e=B.\mathrm{flattenBlockEquiv}(S)\) and \(s\) is the complex parameter on
the outer blocks, the refined parameter satisfies \(t_{e(i,j)}=s_i+v_{i,j}\).
The permutation `refinedPermutation B S σ` sends the position of \((i,j)\)
to the position of \((\sigma i,j)\) in the reordered refinement. Thus it
moves whole lists of inner blocks and preserves their internal order.

`RefinedIntertwiningAtPointStatement` says that for every outer permutation
\(\sigma\) and \(s\), holomorphy of the refined normalized operator at \(t\)
implies holomorphy of the outer operator at \(s\). Write \(\tau\) for the
lifted permutation. For every outer value \(A\) and refined value \(A'\)
there are intertwining equivalences

\[
E_{\mathrm{src}}\colon I(\pi,s)\simeq I(D,t),\qquad
E_{\mathrm{dst}}\colon I(\sigma\pi,\sigma s)\simeq I(\tau D,\tau t)
\]

with \(A'\circ E_{\mathrm{src}}=E_{\mathrm{dst}}\circ A\).
Holomorphy and values are expressed by `IsNormalizedHolomorphicAt` and
`IsNormalizedValue`. The field and representation universe parameters are
independent, with the block carriers in `max uF uV`.

Mœglin and Waldspurger use this comparison for discrete-series refinements.
The formulation isolates the pointwise implication for irreducible admissible
refinements presented as normalized products. In induction in stages, the
outer determinant twist adds \(s_i\) to each inner exponent in block \(i\).
Since the lifted permutation preserves order within a block, its inversions
are exactly the pairs of inner blocks over inversions of \(\sigma\). These
pairs match the unipotent integration variables under induction in stages
and index the factors obtained by multiplying the pair normalizations.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
  §I.11, printed pp. 641–642, and §I.2 (5), printed p. 609.
  `moeglin-waldspurger-1989-residual-spectrum`,
  SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
- J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
  d'après Harish-Chandra*, §IV.1 (14), printed p. 284, gives induction in
  stages for the unnormalized intertwining integral.
  `waldspurger-2003-plancherel`,
  SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
