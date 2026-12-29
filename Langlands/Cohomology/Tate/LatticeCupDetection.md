# Detecting first cohomology by evaluation on lattice cocycles

Let \(G\) be finite and let \(A\) be a \(G\)-module with a Tate class
\(\alpha\in H^2(G,A)\) in the sense of `IsTateClass`. For every finite free
integral \(G\)-lattice \(Z\), evaluation gives a pairing
\[
 H^1(G,Z)\times H^1(G,\operatorname{Hom}(Z,A))\longrightarrow H^2(G,A).
\]
`IsTateClass.detectsLatticeCocycles` proves that the right kernel is zero.

`DetectsLatticeCocycles` expresses the conclusion using inhomogeneous
cochains. Given a crossed homomorphism \(z\) into the group of maps, test
each crossed homomorphism \(b\) into \(Z\) by the two-cochain
\[
 (g,h)\longmapsto g\big(z(h)(g^{-1}b(g))\big).
\]
If every test is a coboundary, there is one additive map \(f:Z\to A\) with
\(z(g)(x)=g f(g^{-1}x)-f(x)\) for all \(g,x\). This form of the criterion
comes from the obstruction to extending an equivariant map along an
inclusion of lattices split as abelian groups.

## Proof

First use tensor coefficients \(A\otimes D\) with \(D\) a finite free
lattice. `Langlands.Endoscopy.LocalDuality.finiteTensor`, applied with
`freeTensorCup` and `normZeroCocycle`, identifies the torsion of the
coinvariants of \(D\) with \(H^1(G,A\otimes D)\). Choose a lift \(x\)
of the coinvariant of the given class and a representative \(a\) of
\(\alpha\). The lift has norm zero. A cocycle representing the class is
\[
 w(g)=\sum_{t\in G}a(g,t)\otimes gt x .
\]
For a cocycle \(b\) in the dual lattice, `FiniteTensor.evaluation_eq`
allows replacement of the given cocycle by \(w\) in the test.
By `normZeroCocycle` the resulting class is
\((-\sum_g b(g)(x))\alpha\). Its vanishing for every \(b\) gives the
same tests as at \(0\). `FiniteTensor.separate` therefore identifies the
coinvariant of \(x\) with zero. This proves `tensor_detect`.

Take \(D=Z^\vee\). The tensor-Hom equivalence sends
\(a\otimes f\) to \(x\mapsto f(x)a\) and intertwines the diagonal
action with conjugation. Under biduality, a dual cocycle of \(D\)
becomes a crossed homomorphism into \(Z\), and contraction becomes the
displayed evaluation. Applying `tensor_detect` and transporting the
resulting coboundary gives \(f\). The proof passes from the integers
to `IntegralScalar` by the canonical ring equivalence to place the
representations in the universe of \(G\).
