# Choosing a lattice in the kernel of a character

`Langlands.Ngo.Counting.LatticeChoiceStatement` states the choice used
immediately before Proposition 8.1.13 of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, pp. 138–140. It combines the extension of Lemma 8.1.12
with the change of lattice in §§8.1.9–10.

Let a commutative group scheme \(G\) act on \(X\), both locally of finite
type over a finite field \(k\). Assume the geometric component group is
finitely generated and the stabilizer fibres at \(\bar k\)-points are
quasi-compact. Write \(P=G(\bar k)\), let \(\sigma\) be geometric Frobenius
and let \(c\) be the component projection. Start with a discrete torsion-free
subgroup scheme \(L\) whose geometric points form a \(\sigma\)-stable subgroup
with finite-index image under \(c\). Assume the fppf quotient of \(X\) by
\(L\) is represented by \(\pi:X\to Y\) with \(Y\) of finite type.

Write \(P_\sigma\) for the coinvariants and \([g]\) for `twistClass σ g`.
For any abelian group \(D\), every homomorphism
\(\kappa:(P_\sigma)_{\rm tors}\to D\) has an extension \(\chi:P_\sigma\to D\)
of finite order and finite image. For **every** finite-order extension,
there is a discrete torsion-free subgroup scheme \(L'\) with
\[
L'(\bar k)=L(\bar k)\cap\{g\in P\mid\chi([g])=1\}.
\]
This subgroup has finite index in \(L(\bar k)\) and is again a component
lattice. Both \(G/L'\) and \(X/L'\) have finite type scheme representatives.
The latter has a finite étale surjection to \(Y\) compatible with the two
quotient maps from \(X\). It is separated over \(k\) if \(Y\) is.

The generality of the target \(D\) comes from `CoinvariantExtensionStatement`.
Lang surjectivity on the neutral group identifies the coinvariants with
those of the component group. A finitely generated abelian group splits as
the product of its finite torsion subgroup and a free group, on which one
can take the extension to be trivial. The pullback of any finite-order
extension along \(g\mapsto[g]\) is Frobenius invariant. Thus the intersection
is the one in `ComponentLatticeStatement`. `DiscreteLatticeStatement`
realizes it over \(k\), `LatticeGroupExistenceStatement` gives the group
quotient and `LatticeRefinementStatement` supplies the change of space
quotient. This module states the combined result.
