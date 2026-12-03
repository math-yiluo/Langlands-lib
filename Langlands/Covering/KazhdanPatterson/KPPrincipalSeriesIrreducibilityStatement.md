# The irreducibility criterion for genuine principal series

`KPPrincipalSeriesIrreducibilityStatement` gives Kazhdan–Patterson Corollary
I.2.8 for an arbitrary nonarchimedean local field \(F\) containing a primitive
\(n\)-th root of unity, with \(r,n\geq 1\) and \(n\) nonzero in \(F\).
It uses the actual parameter-\(c\) cover of \(\mathrm{GL}_r(F)\) and its normalized
diagonal section.

## Cover and inducing data

Let \(H\) be the arithmetic Hilbert pairing for the given primitive-root
witness, or its inverse according to the choice of convention. The proposition
takes the centrality of the kernel of the type \(A\) Steinberg projection for
\(\mathrm{SL}_{r+1}(F)\), a homomorphism \(\psi\) from that kernel to \(\mu_n(F)\),
and its prescribed value \(H(x,y)^{-1}\) on each root defect. It forms
`steinbergKPCocycle` with these inputs and the integer parameter \(c\). The
coefficient exponent condition follows from membership in \(\mu_n(F)\).
The diagonal formula follows from `steinbergKPCocycle_diagonal` and the
Hilbert-symbol interchange law. `steinbergKPCocycle_equiv` identifies the
extension with `kpPullbackCocycle` for the same pushout and parameter. In
particular the section used on the torus has the cocycle of §0.1, p. 39, and
its determinant twist on p. 41.

A supplied `LocalSplitData` for the projection gives the topology as in
Proposition 0.1.2 and p. 43. Fix a faithful coefficient character \(\epsilon\)
and a maximal abelian subgroup \(\Omega\) of the actual covered diagonal torus
\(\widetilde T\). The coefficient subgroup is central in \(\widetilde T\), so
it lies in \(\Omega\). Let \(\omega'\) be a continuous complex character of
\(\Omega\) with this coefficient action. Write \(\omega\) for its restriction
to \(Z(\widetilde T)\).

The object `kpGenuinePrincipalSeries` first induces \(\omega'\) to the
covered torus, then uses normalized induction along the singleton-block
parabolic. The two stages give the source's \(V(\omega')\) by the description
of induction in §I.1, p. 58.

## Root inequalities and conclusion

For each positive root \(\alpha=(i,j)\), with \(i<j\), the test uses
`kpRootPowerCharacter` for the actual diagonal restriction of the cocycle.
In the source notation it is the character
\[
 x\longmapsto \omega_\alpha^n(x)
     =\omega\bigl(s(\operatorname{diag}(1,\ldots,x,\ldots,x^{-1},\ldots,1)^n)\bigr).
\]
If this character differs from both \(|\cdot|_F\) and \(|\cdot|_F^{-1}\)
for every positive root, the genuine principal series is irreducible. Here
\(|\cdot|_F\) is the complex character induced by the residue-normalized absolute
value, and irreducibility is that of the underlying smooth representation.
The root condition is vacuous for rank one. The proposition records the
implication in Corollary I.2.8.

On p. 58 the source chooses a convenient parameter within its
representation-equivalence class to work with permutation lifts. The comparison
of such parameters on pp. 41–42 uses a coefficient change obtained from a
normalized scalar cochain of the determinant. That cochain has value one on the
diagonal coroots and their powers. The root tests and irreducibility therefore
transport under the comparison, and the proposition keeps the parameter \(c\)
of the input extension.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §0.1, pp. 39 and 41–43 (PDF pp. 6 and 8–10), for the torus formula,
parameter comparison and topology, §I.1, pp. 57–59 (PDF pp. 24–26), for the
inducing representations and power pullback, and §I.2, p. 62 (PDF p. 29), for
the root characters. Corollary I.2.8 is on p. 71 (PDF p. 38).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
