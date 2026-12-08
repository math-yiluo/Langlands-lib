# Expansion in finite-place Shahidi source sections

Let \(m=r+1\), \(n=t+1\), and \(N=m+n\). For a finite place \(v\), let
\(\pi_v,\pi'_v\) be the local factors of spectral presentations of \(T\)
and `dualRealization T'`, respectively. Assume the global function satisfies
`IsSection T T'` and that its normalized compact Levi slices satisfy
`HasFiniteSliceSpan` for the two finite slices of these presentations.
Given \(s\in\mathbb C\) and an adelic
argument \(h\) with component \(1\) at \(v\),
`exists_padic_local_sections` proves `PadicLocalSectionExpansionStatement`.
It provides a finite family \(f_i\in I(s,\pi_v\otimes\pi'_v)\) and
complex-linear forms \(\Lambda_i\) on the local pair tensor satisfying
\[
  \Phi(\iota_v(y)h)=|\det y|_v^{s(n-m)/(2N)}
                      \sum_i\Lambda_i(f_i(y))
  \qquad (y\in\mathrm{GL}_{N}(F_v)).
\]
Here \(\Phi\) is the `twisted` global function and \(\iota_v\) is `blockAt`,
which reindexes the local block rank sum to the adelic rank. The module
uses the local factors of the supplied presentations, with their full
restricted tensor tails. It uses no irreducibility or admissibility
hypotheses on those two factors.

For the local parabolic Levi \((l_0,l_1)\), `levFactor` contributes the
half modulus and the power \(\delta_P^{s/N}\). Since
\(\delta_P=|\det l_0|_v^n|\det l_1|_v^{-m}\), that latter power factors
as the character `determinantTwist` of the full determinant times
\(|\det l_0|_v^{s/2}|\det l_1|_v^{-s/2}\). Dividing `twistedLocalSlice`
by `determinantTwist` thus gives the Shahidi covariance scalar. The
character is one on integral matrices, so the normalized slice has
the same open right stabilizer in the canonical p-adic topology.

The proof puts the two exposed local factors in one tensor and the
two tails in another. The tensor interchange and the two presentation
equivalences identify this tensor product with the finite slice tensor
and intertwine the local Levi actions. A basis of the tail tensor
expresses each normalized slice by finitely supported coordinates
in the local pair tensor. Each coordinate has the required parabolic
covariance and uniform right invariance. The union of the supports on
the integral subgroup is finite. Local Iwasawa decomposition and the
preservation of zero coordinates by covariance give the same support
bound on the whole group.

For general \(h\) with component \(1\) at \(v\), the proof factors it
into a parabolic matrix and a compact matrix with the same property.
The parabolic factor commutes with the local insertion and its
unipotent part disappears by left invariance. Each \(\Lambda_i\) is
obtained by inserting the corresponding tail basis vector and evaluating
at the remaining adelic Levi factor, with its `levFactor` scalar.

This expansion is derived from the two normalizations of induction and
the local tensor presentation. It supplies the source sections for the
operator in F. Shahidi, *Fourier transforms of intertwining operators
and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111,
(0.1), p. 72, in the finite-place factorization of C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm.
Sup. (4) 22 (1989), 605–674, §II.1 and Lemma III.1.
