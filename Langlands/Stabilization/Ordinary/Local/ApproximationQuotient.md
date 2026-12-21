# The finite quotient at three identified places

`Langlands.Stabilization.Ordinary.Local.ApproximationQuotientStatement`
isolates the duality argument for (8.7) of Arthur, *A stable trace formula
III*, §8, Lemma 8.1, pp. 118–123.

Let \(\Gamma\) be a finite group acting by automorphisms on a group
\(A\) isomorphic to \((\mathbf C^\times)^I\) for some finite set \(I\).
The statement first asserts finiteness of \(H^1(\Gamma,A)\). The
coordinate isomorphism need not respect the action. In Arthur's setting
\(\Gamma\) is the Galois group of the splitting extension and \(A\) is
the complex dual torus.

Write the local product as \(X=T\times T\times T\times R\) after
identifying three places in \(U\), with all other factors grouped in
\(R\). The groups \(T,R\) are abelian topological groups. Let \(S\) be
a subgroup of \(X\), with quotient map \(q:X\to Q=X/\overline S\).
In the application \(S\) is the subgroup (8.4) for \(W=W(\dot E,V)\).
Thus the closure is taken in the product at \(V\).

The second assertion uses the following hypotheses.

* A map \(P\) from \(H^1(\Gamma,A)\) onto the continuous
  \(\mathbf C^\times\)-valued characters of \(Q\) takes the neutral
  class to the trivial character. This is the character description
  after (8.5)–(8.6), pp. 120–121.
* Continuous characters separate the identity from every other point
  of \(Q\), as in duality for locally compact abelian groups.
* A class whose character is trivial on the first local factor is
  neutral. At the distinguished place the decomposition group is the
  whole Galois group. The hypothesis expresses the resulting detection
  by local restriction and the local correspondence for tori.
* The three restrictions of each character \(P(c)\) agree under the
  chosen identifications.

Then \(Q\) is finite and discrete. There are continuous homomorphisms
\(\pi:T\to Q\) and \(\rho:R\to Q\), with \(\pi\) surjective, such that
\[
q(a,b,c,r)=\pi(a)\pi(b)\pi(c)\rho(r).
\]
Setting all but one coordinate to one identifies these maps with the
canonical maps on the factors. In particular, \(\pi\) induces the
isomorphism in (8.7) after dividing by its kernel. The displayed
product equals one exactly on \(\overline S\), giving the closure
condition of `ThreePlaceVanishingStatement`. The arithmetic
parametrization of the characters and their local compatibility are
separate from this implication.
