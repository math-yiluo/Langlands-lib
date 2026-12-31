# Three double-coset averages

`HeckeAverage.triple` isolates a Haar integral calculation used in the
Hecke formula of Waldspurger, *Endoscopie et changement de caractéristique,
intégrales orbitales pondérées* (2009), Proposition 4.5, pp. 1780–1782.
This is a general group-theoretic version of the averaging step.

Let \(G\) be a second countable Hausdorff topological group with an
s-finite left and right invariant Haar measure \(\mu\). Take a compact
open subgroup \(A\), a compact subgroup \(K\), and a subgroup \(L\le K\).
Suppose \(cAc^{-1}\le L\) and \(Lc\subseteq cAK\). Thus \(L\) is open,
and hence closed and compact. Write \(D_g=LgL\) and
\(q_g=[L:L\cap gLg^{-1}]\).

For a continuous right \(K\)-invariant real function \(f\), assume that
for each \(i\in L\) there are \(j,j'\in L\) such that for all \(x\)
\[
 f(iax)=f(ajx), \qquad f(aibx)=f(abj'x).
\]
Then for any \(y_0,z_0\in L\),
\[
 \frac{1}{\mu(A)}\int_A f(ay_0bz_0ck)\,d\mu(k)
 =
 \frac{1}{q_a q_b q_c\,\mu(L)^3}
 \int_{D_a}\int_{D_b}\int_{D_c} f(xyz)\,d\mu(z)\,d\mu(y)\,d\mu(x).
\]

To compare the two averages, first integrate \(F(ckc^{-1}z)\) over
\(A\times D_c\) for any continuous right \(K\)-invariant \(F\).
Compactness gives integrability. For fixed \(k\), left translation
by \(ckc^{-1}\in L\) preserves the integral over \(D_c\). For fixed
\(z\in D_c\), write \(z=ck_0t\) with \(k_0\in A\), \(t\in K\), using
\(Lc\subseteq cAK\) and \(L\le K\). Right invariance of \(F\) under
\(K\) and right translation by \(k_0\) on \(A\) give the integral of
\(F(ck)\) over \(A\). Fubini now identifies the normalized averages
on \(D_c\) and \(A\).

For \(x\in D_a\) and \(y\in D_b\), the two identities for \(f\) move
all intervening elements of \(L\) into a left translation of \(z\).
The innermost integral is therefore independent of \(x,y\). Evaluate
it at \(x=ay_0,\ y=bz_0\) and apply the preceding comparison with
\(F(z)=f(ay_0bz_0z)\). Finally `HarishChandraSchwartz.measure_doubleCoset`
gives \(\mu(D_g)=q_g\mu(L)\). The open subgroup \(L\cap gLg^{-1}\) of
the compact group \(L\) has finite index, so each index is nonzero and
the three factors cancel.
