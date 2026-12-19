# Lattice points in the faces cut out by integral functionals

This file is linear algebra over \(\mathbb Z\) and \(\mathbb R\), with no group
schemes. Let \(L\) be an abelian group, \(E\) a real inner product space and
\(w : L \to E\) an additive map. The results say that a point \(h\) of the real
span of \(w(L)\) can be replaced by a lattice point \(w(\nu)\) that keeps the
signs of \(h\) on a finite set of vectors \(R\) and stays orthogonal to a finite
set \(Z\) of vectors orthogonal to \(h\), provided the inner products with the
vectors of \(Z\) are integral on \(w(L)\).

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, p. 144, this is used to pass from a regular point \(H\) of
\(\mathfrak a_{\tilde M}\) to a cocharacter with the same positive roots in the
groups \(\tilde G\) and \(D\) at once, the roots of \(D\) vanishing at \(H\)
being kept orthogonal. The source does not state the step; the proofs here are
standard: flatness of \(\mathbb R\) over \(\mathbb Z\) and rounding of real
coefficients.

## Results

- `mem_span_image_of_inner_eq_zero`: suppose every \(\alpha\in Z\) has an
  additive map \(\varphi_\alpha : L\to\mathbb Z\) with
  \(\langle\alpha,w(\nu)\rangle=\varphi_\alpha(\nu)\). Then a point \(h\) of
  the real span of \(w(L)\) with \(\langle\alpha,h\rangle=0\) for all
  \(\alpha\in Z\) lies in the real span of \(w(K)\), where
  \(K=\{\nu : \langle\alpha,w(\nu)\rangle=0\ \forall\alpha\in Z\}\).

  Proof: write \(h=W(t)\) for \(t\in\mathbb R\otimes_{\mathbb Z}L\), where
  \(W\) is the base change of \(w\). The map
  \(\Phi=(\varphi_\alpha)_\alpha : L\to\mathbb Z^Z\) has kernel \(K\), and
  \(\mathbb R\otimes\Phi\) sends \(t\) to
  \((\langle\alpha,h\rangle)_\alpha=0\) (through
  `TensorProduct.piScalarRight`). Since \(\mathbb R\) is flat over
  \(\mathbb Z\), the sequence \(0\to\mathbb R\otimes K\to\mathbb R\otimes
  L\to\mathbb R\otimes\mathbb Z^Z\) stays exact
  (`Module.Flat.lTensor_exact`), so \(t\) comes from
  \(\mathbb R\otimes K\) and \(h\) lies in the span of \(w(K)\).

- `exists_mem_sign_of_mem_span` (rounding): for a subgroup \(K\) of \(L\) and
  \(h\) in the real span of \(w(K)\), some \(\nu\in K\) has
  \(\langle\alpha,w(\nu)\rangle>0\) wherever \(\langle\alpha,h\rangle>0\) and
  \(\langle\alpha,w(\nu)\rangle<0\) wherever \(\langle\alpha,h\rangle<0\),
  for \(\alpha\in R\).

  Proof: write \(h=\sum_k c_k w(\nu_k)\) with \(\nu_k\in K\). The sign
  conditions hold for \(\sum_k t_k w(\nu_k)\) when \((t_k)\) lies in a ball of
  radius \(\varepsilon\) around \((c_k)\). For an integer
  \(D>1/\varepsilon\) put \(n_k=\lfloor Dc_k\rfloor\); then \((n_k/D)\) lies
  in that ball, and \(\nu=\sum_k n_k\nu_k\in K\) has
  \(w(\nu)=D\sum_k(n_k/D)w(\nu_k)\), with the same signs since \(D>0\).

- `exists_sign_of_inner_eq_zero`: under the hypotheses of the first result,
  for every finite set \(R\) there is \(\nu\in L\) with
  \(\langle\alpha,w(\nu)\rangle=0\) for \(\alpha\in Z\) and with the signs of
  \(h\) on \(R\) as in the rounding result. It is the rounding result applied
  to the subgroup \(K\) of the first result.
