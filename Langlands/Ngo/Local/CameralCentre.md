# The central image on the cameral cover

`Langlands.Ngo.Local.CameralCentreStatement` gives the calculation on
sections used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Corollary 3.9.6 and Proposition 3.9.7, pp. 52–53. It combines the tame
description of the component map with evaluation at the closed point
of a branch. The independence of the cyclic torsion formula from the
choice of generator is part of this derived formulation.

Let \(K\) be algebraically closed of good characteristic for the based
datum. Write \(R=K[[t]]\), \(F=K((t))\), \(W\) for the Weyl group,
\(X,Y\) for the character and cocharacter lattices, and \(Q\subset X\)
for the root lattice. Assume the cameral algebra \(C\) of the arc is
finite free of rank \(|W|\) over \(R\) and injects into its generic
fibre. Fix a geometric lift with free orbit and let \(\pi:I\to W\)
be its monodromy. Take a compatible branch \(r\) of the normalized
cover in the integers of the monodromy field \(L\), and a residue map
\(s\) to \(K\) such that \(sr\) is invariant under \(\pi(I)\).
Write \(b\) for the pullback of \(r\) to \(C\).

The statement asserts that \(L/F\) is finite Galois and that
`CameralCentreFormula` holds for the restriction of inertia to \(L\),
the generic evaluation of \(r\), and the integral branch \(b\).
The formula concerns the \(W\)-fixed Weil restriction of the torus
on \(C\).

* There is a unique homomorphism \(f\) from its \(F\)-points to
  \(Y_I\) satisfying the tame formula in every coordinate. In a
  coordinate with compatible primitive root and inertia generator,
  \(f(p)=[m]\) exactly when `tameRepresents` holds for the branch
  evaluation of \(p\) and the character pairing with \(m\).
* There is a unique identification
  \(j:\operatorname{Hom}((X_I)_{\rm tors},K^\times)
  \simeq (Y_I)_{\rm tors}\) satisfying `IsCentreTorsion` for every
  such choice and the following comparisons. The map \(f\) is
  surjective. For an integral section \(q\), evaluate its reduction
  along \(sb\), descend to \(X_I\), and restrict to torsion. Its image
  under \(j\) is the class of the generic section. In particular that
  class vanishes exactly when the restricted character is trivial.
* For a central section given by \(\chi:X/Q\to R^\times\), its class
  is `centreToCoinvariants` of the component of the constant coefficient
  of \(\chi\). These classes form precisely the kernel of `coinvariantMap`
  from \(Y_I\) to the auxiliary cocharacter coinvariants.

The assertion fixes the branch data throughout. Identifying a quotient
of these points with a geometric local Picard component group is a
separate step.
