# Rectangular tests for transfer to a product

`TensorCosetsStatement` reduces the two finite systems in `CosetVolumes`
and `CosetIntegrals` to calculations on the individual factors of an
endoscopic product. It is an auxiliary result for the Fourier transfer
step of AGIKMS, arXiv:2410.13504v3, Appendix D.3, pp. 183–187.

Take rows $X_i$ on the source, $A_i,B_i$ on two finite dimensional spaces
over the same nonarchimedean local field, and $T_i$ on their product.
Assume that the distribution of $T_i$ equals the tensor of those of
$A_i$ and $B_i$. Use the indicated measures and bicharacter on the source.
On the factors use symmetric nondegenerate forms with the same unitary
additive character. On the product take the orthogonal sum pairing, with
symmetry and nondegeneracy as in the statement, and product Haar measure.
Fix the complex scalar $\gamma$.

* For each source lattice coset, fix a finite list of pairs $(u_j,v_j)$
  of factor cosets. On every finite set of indices require that the source
  volume column be a linear combination of the columns with entries
  $A_i.\mathrm{volume}(u_j) B_i.\mathrm{volume}(v_j)$. The coefficients
  may depend on the finite index set.
* For each row and finite lists of source cosets and pairs of factor
  cosets, require a common finite linear combination of rows. On the
  source the combination of volumes gives $\gamma$ times the row's
  character integral `gauss`. On each pair the combination of products
  of volumes gives the product of the two factor character integrals.

The conclusion gives both finite systems for $X,T$ on arbitrary lattice
cosets, including cosets of subgroups that do not split as products.
