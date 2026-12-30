# Automorphic occurrence detected by a nonzero pair trace

`heckeConstituent` proves `HeckeConstituentStatement` for a spectrum $S$ with coefficients $d$ and an automorphic model $O$. It assumes `HeckeConstituent.FromForms` for each representation with $d_i \ne 0$. This hypothesis supplies the realization of the finite adelic action on a simple subquotient of forms. The proof derives occurrence of the specified family from this realization and the trace on the given test.

Fix a level $V$ containing the ramified places, a pair $(\nu,c)$, a family $a$ realizing $c$, and a left outside invariant test $\phi$. If the pair trace on $\phi$ is nonzero, `HeckeShellTypes.nonzero_part` gives an index $i$ with nonzero coefficient in the pair and nonzero twisted character on $\phi$. By `HeckeConstituent.labels`, the original coefficient $d_i$ is nonzero, the infinitesimal character is $\nu$, and the spherical label outside $V$ is $c$.

Apply `FromForms` at this $i$ to obtain a simple subquotient $Y/Z$ and a map $M$ with kernel $Z$ on $Y$ whose image on $Y$ contains the test-generated vectors. The two conditions in `HeckeSpectrum.Family.OccursIn` hold on this same subquotient.

* `HeckeConstituent.simultaneous` uses the nonzero character on $\phi$ to lift a nonzero vector in the image of the integrated test operator. Left invariance and the level equality in `AdelicLevels.Realizes` give a nonzero class fixed simultaneously outside $V$.
* For each $p\notin V$, `HeckeConstituent.eigen_mod` uses $M$, the ramification bound, the spherical label and `AdelicLevels.Realizes` to give the double coset equation modulo $Z$ on every class fixed at $p$. The scalar is the evaluation at $a_p$.

Thus $Y/Z$ witnesses `a.Automorphic O`. The proof returns the same $i$ with $d_i\ne 0$, both labels and the nonzero character value on $\phi$.
