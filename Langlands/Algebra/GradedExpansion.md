# Homogeneous coefficients and evaluation

Let \(R,S\) be integer-graded algebras over a field \(F\), with homogeneous
parts \(H_n,J_n\), and let \(p:R\to S\) be a degree-preserving ring map.
Fix a finite family \(c_i\in J_{w_i}\). Assume the map
\[
 (f_i)_i \longmapsto \sum_i c_i\,p(f_i)
\]
is injective. `GradedExpansionStatement` says that if the displayed sum
is \(x\in J_d\), then \(f_i\in H_{d-w_i}\) for every index \(i\).
It also gives the following evaluation rule. Let \(e:S\to A\) be a ring
map into any ring such that \(e\circ p\) vanishes on \(H_n\) for each
\(n\ne0\). If \(i\) is the unique index with \(w_i=d\), then
\[
 e(x)=e(c_i)\,e(p(f_i)).
\]
The factors in the products are ordered. The rings can be noncommutative.

This is an auxiliary calculation for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 7.5.1, p. 122. In the application to a
projective scheme with an abelian variety action, the exterior basis on
the group gives the family \(c_i\) on the product. Restriction to a point
in the second factor kills the coefficients of nonzero degree. The
evaluation rule singles out the top exterior monomial when \(d\) is the
number of generators.
