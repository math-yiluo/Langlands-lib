# The arithmetic endomorphism on inertia coinvariants

For the torus normalization of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, `TorusArithmeticOrder` computes the compact order by imposing inertia and Frobenius relations simultaneously. Here those two steps are separated so that both the kernel and the cokernel of the second map are available for comparison.

Let \(I\) be a normal subgroup of \(\Gamma\) and \(X\) an integral representation. `onInertia` lets \(\phi\in\Gamma\) act on \(X_I\), the coinvariants under \(I\). The action descends because \(\phi i\phi^{-1}\) lies in \(I\) for every \(i\in I\). Define `difference` on \(X_I\) to be \(\phi-q\).

The composite from \(X\) to the cokernel of this difference kills both kinds of relations. Conversely, if the image of \(x\) in \(X_I\) is \((\phi-q)y\), lift \(y\) to \(X\) and subtract its image under \(\phi-q\) from \(x\). The remainder is an inertia relation. This proves `ker_projection`. Surjectivity of both quotient maps then gives `cokernelEquiv` from `ResidueQuotient` to the cokernel.

If \(\phi^m\) acts trivially on \(X\) for some \(m>0\), every element of the kernel of `difference` is annihilated by \(q^m-1\), by iterating the relation \(\phi z=qz\). For \(q>1\) and finitely generated \(X\), the kernel is therefore a finite torsion group.
