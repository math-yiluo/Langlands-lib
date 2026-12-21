# Rational conjugacy under change of twist representative

`RationalTwistTransportStatement` is a group formulation of the change of
centralizer and independence of choices used on p. 145 of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, in the proof of Proposition 8.2.5.
It concerns the homomorphisms giving the actions on cosets.

Take two instances of `IsFrobeniusModel`, with extension maps
\(f:A\to T\) and \(i:H\to G\) and Frobenius automorphisms \(\sigma,\rho\)
on \(T,G\). The groups \(A,T\) are commutative. Fix an equivariant
homomorphism \(t:T\to G\) and an equivariant surjection \(\kappa:T\to P\)
to a commutative group with automorphism \(s\), with kernel the designated
integral subgroup of \(T\).

Suppose \(t(z)\rho(b)=b\). There is a unique homomorphism \(d:A\to H\)
satisfying `DescendsConjugation`, that is,
\[
t(f(a))b=b i(d(a))\quad(a\in A).
\]
If \(t\) is injective then so is \(d\). For a second such triple
\((z',b',d')\), equality of the classes of \(\kappa(z),\kappa(z')\) in
\(P_s\) is equivalent to the existence of \(y\in T\) and \(h\in H\) with
\[
yz\sigma(y)^{-1}=z',\qquad t(y)b=b'i(h),\qquad
 d'(a)=h d(a)h^{-1}\quad(a\in A).
\]
In particular, the same rational element comparing trivializations after
changing the twist also conjugates the two actions.
