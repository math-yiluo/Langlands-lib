# Testing a polarized cap model at closed points

`CapModelClosedTestStatement` concerns a finite type scheme X over a
perfect field, with Noetherian underlying space. Let H and A be bounded
constructible complexes, c a derived morphism H ⊗ A → A, and ω an
alternating coefficient pairing on ordinary degree −1 of H. Let Z be
any locally closed subset of X. If `HasPolarizedCapModelAt` holds at
each point of Z which is closed in X, it holds at every point of Z.
The model includes the surjection with radical kernel and lifts of the
exterior generators for the cap operators of this same c.

This is a derived reduction for applying the fibre argument in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.4–7.5, pp. 117–118
and 122–124, to the support calculation in §7.7, pp. 129–130. The
pairing is motivated by §7.1.4, pp. 111–112. On the reduced closure
of a given point use a common open of lissity for H and A. The
Jacobson property gives a closed specialization in the prescribed
subset on that open. Transport on the stratum gives the necessary
isomorphisms of geometric stalks. This argument leaves the construction
of the closed fibre models and the pairing as separate inputs.
