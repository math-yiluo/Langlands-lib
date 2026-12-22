# The pinned complex dual group in Chevalley matrix coordinates

This module fixes matrix coordinates for the complex dual group `Ngo.complexDual D` of a based
root datum `D`. It uses the Chevalley group `basedChevGroup ℂ (dualDatum D).datum
(dualDatum D).base` (`chev D`) and its Chevalley data `cdata D`, which realize the pinned
complex group with based root datum dual to `D`.

- `embedding D` is the closed matrix embedding `(chev D).i` of the complex dual into
  $\mathrm{GL}_{n_0}$, and `mat D` sends a complex point to its matrix. `mat_injective` holds
  because the embedding is a monomorphism.
- `mat_dualSection`: a point $\kappa\in\operatorname{Hom}(Y,\mathbb C^\times)$ of the dual torus,
  placed in the dual group by `Ngo.dualSection`, has the diagonal matrix
  `(cdata D).torusHom κ`. This is the identity `(chev D).t_comp` between the torus of the
  Chevalley group and its diagonal matrix model.
- `gaPoint r` is the complex point of the additive group with coordinate $r$, and
  `rootPoint D j r` $=x_j(r)$ is its image in the root group of the dual root indexed by
  $j$. `rootPoint_add` says that $r\mapsto x_j(r)$ is additive. `mat_rootPoint` identifies its
  matrix with the Chevalley root matrix `(cdata D).x j r`, using `(chev D).u_comp`.
- `dualSection_conj_rootPoint` is the torus action on root groups,
  $$\kappa\,x_j(r)\,\kappa^{-1}=x_j\bigl(\kappa(\alpha_j^\vee)\,r\bigr),$$
  where $\alpha_j^\vee$ is the coroot `D.datum.coroot j`, which is a root of the dual group. It
  follows from `ChevalleyData.torusHom_conj_x` after applying the injective map `mat D`.
