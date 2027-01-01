# Fixed components and the number of integral twisted classes

`TwistedCountStatement` gives the component form of J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §5.7(ii,iii), pp. 65–68. It uses the group \(I=Z_G^\theta G_\eta\) on geometric points, with \(N=G_\eta\) the connected centralizer. The constant is computed on \(I/N\), as in (3) on p. 67. Identification with the component group of the pinned torus is a separate comparison.

Assume the Waldspurger group bound and a reductive integral model. Take `HyperspecialTwistData` with integral base point \(\eta\) and an extension of its tame adjoint automorphism to the model. Choose any surjection \(q:I\to C\) to a finite abelian group with kernel \(N\). A component is fixed if some representative \(a\) satisfies \((\sigma a)^{-1}a\in N\) for every absolute Galois automorphism \(\sigma\).

The fixed components are precisely the images of points of \(I(F)\) integral in the ambient model. Their number equals \([I(F):N(F)]\). For every transversal of \(G(F)\backslash Y_\eta/I\), the indices for which a rational translate of \(y\eta y^{-1}\) by conjugation belongs to the twisted unit form a finite set of this same size. Each surviving representative also has this rational index for the transported subgroups \(yNy^{-1}\subseteq yIy^{-1}\).

The integral lifting assertion comes from the Lang equation in the neutral subgroup. The relation to surviving classes uses `Weighted.HyperspecialTwistIndexStatement` and the double class of the identity, without requiring that the transversal contain the identity.
