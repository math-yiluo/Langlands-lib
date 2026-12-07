# Compact-finite vectors of irreducible admissible representations of the Harris norm-one group

The module `Langlands.Shimura.HarrisUnitaryAnalyticIrreducibility` (file
`Langlands/Shimura/Unitary/HarrisUnitaryAnalyticIrreducibility.lean`) proves the
irreducibility of the \(K\)-finite vectors for the Harris norm-one group
\(G=\)`HarrisUnitaryGroup n I d` and its compact subgroup \(K=\)`harrisUnitaryCompact n I d`. Its
main theorem, `harrisUnitary_mem_of_isFiniteVector`, is the form of Harish-Chandra's theorem
(Wallach, *Real Reductive Groups I*, Theorem 3.4.12) used for
`Langlands.Shimura.KottwitzReal.HarrisRealFinitePartIrreducibilityStatement`. Unlike
`HarrisAdmissibleClosure`, it does not assume unitarity: it uses analyticity of matrix
coefficients instead of orthogonal projections.

## Declarations

- `harrisUnitaryExp_add_smul`: \(\exp((s+t)Y)=\exp(sY)\exp(tY)\).
  `harrisUnitaryExp_apply_eq` gives the resulting identity
  \(\pi(\exp(rY))u=\pi(\exp(sY))\pi(\exp((r-s)Y))u\).
- `hasDerivAt_harrisUnitaryExp_apply`: if the orbit map of \(u\) is differentiable at the
  identity, then \(r\mapsto\lambda(\pi(\exp(rY))u)\) has derivative
  \(\lambda(\pi(\exp(sY))\,d\pi(Y)u)\) at every \(s\), where \(d\pi(Y)=\)`harrisOrbitDerivative π Y`.
- `exists_iteratedDeriv_harrisUnitaryExp_apply`: let \(W\) be a subspace of vectors with
  differentiable orbit maps, stable under every \(d\pi(Y)\). Then every iterated derivative of
  \(r\mapsto\lambda(\pi(\exp(rY))u)\), \(u\in W\), is \(r\mapsto\lambda(\pi(\exp(rY))u')\) for some
  \(u'\in W\).
- `harrisUnitaryExp_apply_mem_topologicalClosure`: for such \(W\), if all the coefficients
  \(t\mapsto\lambda(\pi(\exp(tY))w)\), \(w\in W\), are analytic at \(0\), then the closure
  \(\overline W\) is invariant under every \(\pi(\exp(tY))\).
- `contDiffAt_harrisUnitaryExp_apply_apply`: smoothness of \(Y\mapsto\pi(g\exp Y)u\) for all
  \(g\) gives smoothness at \(0\) of \(Y\mapsto\pi(\exp Y)\pi(g)u\), through
  \(\exp(Y)g=g\exp(g^{-1}Yg)\).
- `harrisUnitary_mem_of_isFiniteVector` (main theorem). Let \(\pi\) be a continuous
  representation of \(G\) on a complex Banach space \(V\), topologically irreducible (every
  closed \(G\)-invariant subspace is \(0\) or \(V\)) and admissible for \(K\). Let \(W\ne0\) be a
  subspace of \(K\)-finite vectors that is \(K\)-stable and such that for every \(Y\) in the real
  Lie model and \(w\in W\) the curve \(t\mapsto\pi(\exp(tY))w\) has a derivative at \(0\) lying in
  \(W\). Then every \(K\)-finite vector of \(V\) lies in \(W\).
- `exists_isFiniteVector_ne_zero`: a continuous representation of \(G\) on a nonzero Banach space
  has a nonzero \(K\)-finite vector, because \(K\)-finite vectors are dense
  (`dense_normCompactFinite_of_dense_weights`, with the faithful matrix representation
  `harrisUnitaryCompactMatrixRep` of \(K\) and `dense_finiteWeights`).

## Proof of the closure invariance

Let \(u\in W\) and suppose \(\pi(\exp(tY))u\notin\overline W\). Hahn–Banach on the quotient by
\(\overline W\) gives a continuous functional \(\lambda\) vanishing on \(\overline W\) with
\(\lambda(\pi(\exp(tY))u)\ne0\). The function \(f(r)=\lambda(\pi(\exp(rY))u)\) is analytic at every
\(s\), since \(f(r)=\lambda'(\pi(\exp((r-s)Y))u)\) for \(\lambda'=\lambda\circ\pi(\exp(sY))\). Its
iterated derivatives at \(0\) are values \(\lambda(u')\) with \(u'\in W\), hence zero. So \(f\)
has infinite order at \(0\) and vanishes identically on \(\mathbb R\) (Mathlib's
`AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero`), a contradiction. Continuity of
\(\pi(\exp(tY))\) extends the inclusion from \(W\) to \(\overline W\).

## Proof of the main theorem

The group \(G\) is a closed matrix group, hence a Lie group with Lie algebra the real Lie model
(`isExpLieAlgebra_of_isClosed`). Its compact subgroup \(K\) carries a Haar probability measure.

1. *Smoothness.* By `isSmoothVector_of_normCompactFinite_lieGroup`, every \(K\)-finite vector is
   smooth. So the vectors of \(W\) have smooth translated orbit maps and differentiable orbit
   maps at the identity.
2. *Derivative stability.* The hypothesis on \(W\) gives \(d\pi(Y)W\subseteq W\), by
   `harrisOrbitDerivative_eq_of_hasDerivAt`.
3. *Analyticity.* By `exists_monic_aeval_harrisCompactLaplacian_eq_zero`, each \(w\in W\) is
   annihilated by a monic polynomial in the Laplacian on \(W\). By
   `analyticAt_harrisUnitaryExp_apply`, its coefficients along one-parameter subgroups are
   analytic at \(0\).
4. *Invariance.* Hence \(\overline W\) is invariant under every \(\exp(tY)\) and, by continuity,
   under \(K\). The elements \(a\) with \(\pi(a)\overline W\subseteq\overline W\) and
   \(\pi(a^{-1})\overline W\subseteq\overline W\) form a subgroup containing \(K\) and all
   \(\exp Y\). By `harrisUnitaryGroup_eq_top_of_compact_exp` it is all of \(G\) when \(n>0\). For
   \(n=0\) the group is trivial.
5. *Conclusion.* Irreducibility and \(W\ne0\) give \(\overline W=V\). A \(K\)-finite vector in the
   closure of a \(K\)-subrepresentation of \(K\)-finite vectors lies in it, by admissibility
   (`mem_compactSubrepresentation_of_mem_closure`). So every \(K\)-finite vector lies in \(W\).
