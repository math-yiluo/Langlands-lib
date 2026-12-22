# The dual torus in the matrix dual group

This module describes the dual torus $\widehat T=\operatorname{Hom}(Y,\mathbb C^\times)$
inside the image of the induced representation $\rho$ = `rep D φ`.

- `rep_dualSection_val`: $\rho$ is diagonal on the dual torus,
  $\rho(\kappa)=\operatorname{diag}(\kappa(w_i))$. The weight `torusWeight D φ i` at the index
  $(q,c)$ is the image of the Chevalley weight `(cdata D).wt c` under the coweight map of
  $\varphi(q)^{-1}$.
- `mem_extendedNormalizer`: a point $h$ of $\widehat G$ with
  $h\kappa h^{-1}=\kappa\circ f$ for a lattice automorphism $f$ of $Y$ normalizes the dual
  torus in the extended dual group (`Ngo.extendedNormalizer`).
- `exists_conj_iff_weyl`: for a lattice automorphism $f$ of $Y$,
  $$\bigl(\exists x\in\rho(\widehat G)\ \forall\kappa:\ x\rho(\kappa)x^{-1}=\rho(\kappa\circ f)\bigr)
  \iff \exists w\in W(D)\ \forall y:\ w^\vee(y)=f(y),$$
  where $w^\vee$ is the coweight map of $w$. Both directions use the Weyl quotient
  `Ngo.dualNormalizer` of the normalizer of the dual torus in the extended dual group. It
  maps exactly the torus to the identity and records the induced automorphism of the dual
  torus. An element of $\widehat G$ has trivial outer component, so its image lies in the
  Weyl group, and its action on $\widehat T$ is the action of that Weyl element. Conversely a
  Weyl element lifts to the normalizer, and the lift lies in $\widehat G$.
- `rep_range_inf_centralizer`: the dual torus is its own centralizer in $\rho(\widehat G)$. A
  centralizing element normalizes the torus with $f=\mathrm{id}$. Its image in the Weyl
  quotient acts trivially, so it is trivial by faithfulness (`DualNormalizer.action_faithful`),
  and the element lies in the torus.
