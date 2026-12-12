# Fixed Cartan subalgebras for regular elements in groups of inner type

`Langlands.RealReductive.InnerTypeRegularCartanStatement R` assumes that the adjoint
action of the linear real reductive group $G$ is of inner type. For every regular
$g\in G$ it asserts that $\mathfrak g^g=\ker(\operatorname{Ad}(g)-1)$ is a Cartan
subalgebra. For a regular $\gamma\in {}^0G$ it gives two additional conclusions.

* The centralizer of $\gamma$ in ${}^0G$ normalizes the Cartan subgroup
  $H=Z_{{}^0G}(\mathfrak g^\gamma)$.
* There is an $x\in {}^0G$ such that $\mathfrak g^{x\gamma x^{-1}}$ is a
  $\theta$-stable Cartan subalgebra.

In particular, normalization makes sense even when $H$ is nonabelian. No inclusion
of $H$ in the centralizer of $\gamma$ is asserted.

## Origin

This is a derived formulation of the regular fixed algebra and the choice of Cartan
used for orbital integrals in N. R. Wallach, *Real Reductive Groups I* (1988),
§2.4.4, printed pp. 63–64, and §7.4.1, printed p. 243. Conjugation transports
fixed algebras and their pointwise centralizers equivariantly. This accounts for
the normalization conclusion and allows the choice of a θ-stable representative
to be expressed in terms of a conjugate of the original element.
