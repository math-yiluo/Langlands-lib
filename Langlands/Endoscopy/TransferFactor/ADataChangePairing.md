# Pairing the change class on one orbit

The argument for Langlands and Shelstad, *On the definition of transfer
factors* (1987), Lemma 3.2.D, separates two cases for a symmetric orbit.
The notation is that of `ADataChangeEvaluation`.

* If $b_\alpha=u\tau(u)$ with $u$ fixed by the root stabilizer and
  $\tau\alpha=-\alpha$, set $d_{\sigma\alpha}=\sigma(u)$. Stabilizer
  invariance makes this well defined. Then $b_x=d_xd_{-x}$, so the class
  is trivial.
* Otherwise realize the signed lattice as the cocharacters of $S$ with a
  map to the given torus $T$ sending $e_x$ to $y_x$. The coordinate norm
  test proves that the class on $S$ is nontrivial. Under `torusDuality` its
  image in the torsion coinvariants is therefore nonzero. The signed
  lattice calculation identifies that image with the class of $e_\alpha$.
  Evaluation at the pulled-back dual point and `torusCupDescent` give the
  value $\kappa(y_\alpha)$ on $T$. This computes the needed value without
  a separate invocation of Shapiro's lemma.

On a symmetric orbit the fixedness of $\kappa$ and oddness of $y$ make
$\kappa(y_\alpha)$ equal to its inverse, so any value other than $1$ is
$-1$. For asymmetric roots `class_eq_one_asymmetric` orders the orbit set
and puts $d_x=b_x$ on the earlier member of each opposite pair of orbits
and $d_x=1$ on the later member. This gives the required equivariant
factorization simultaneously for all those roots, as in Lemma 2.2.C.
