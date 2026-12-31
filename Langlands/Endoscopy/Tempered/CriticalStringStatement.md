# A single cuspidal string for the discrete labels

`CriticalStringStatement` is the spherical consequence of the general linear discrete spectrum description used for a main discrete term. Its input is `GeneralLinearCuspidalDatumGramClassStatement`, the decomposition of the packet space of one cuspidal datum in terms of Gram matrices. The conclusion concerns each irreducible subrepresentation of the canonical right action on \(L^2([\mathrm{GL}_{r+1}])\) over a number field with compact additive adele quotient.

There are \(m>0\), \(d\geq 0\) with \(m(d+1)=r+1\), a cuspidal realization of rank \(d+1\) trivial on the positive split centre, and a spectral presentation of that realization. At every finite place outside its exceptional set the spherical Hecke algebra acts on the spherical vectors of the given subrepresentation through a character. Its values on the standard Hecke elements correspond to the multiset obtained from the cuspidal Satake multiset by scaling once for each exponent
\[
 (m+1)/2-(j+1),\qquad 0\leq j<m,
\]
and adding the resulting multisets. The scale is the value of the corresponding norm power at a uniformizer. This formulation includes the cuspidal case \(m=1\).

The source is Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, theorem on p. 606 and the decomposition of §II.3 (`moeglin-waldspurger-1989-residual-spectrum`, SHA-256 `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). For the split-centre convention and the isobaric shifts see Getz and Hahn, *An Introduction to Automorphic Representations*, §10.8, pp. 289–290, Theorem 10.8.1 and the displayed unramified factors (`getz-hahn-2024-automorphic-representations`, SHA-256 `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`). The Lean assertion retains the Gram matrix hypothesis and records only the spherical data. It claims neither uniqueness nor a global isomorphism with the Speh representation.
