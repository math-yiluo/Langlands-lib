# Connectedness of the full pinned fixed group

`ParticularDual.AdjointFixedStatement` formulates the connectedness used at
the end of Mœglin–Waldspurger III.6.2, p. 382, for the pinned dual
automorphism. The dual there is adjoint since the source is simply connected
(p. 381). This is the fixed group in the maximal representative used in
VII.9.7, p. 931. The sources are *Stabilisation de la formule des traces
tordue*, `moeglin-waldspurger-2016-twisted-stabilization-1` (SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `moeglin-waldspurger-2016-twisted-stabilization-2` (SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).

This derived statement separates the geometric input from the construction
of an L-group. It allows any split pinned complex reductive group with
trivial centre on complex points and a pinning-preserving automorphism of
finite order. A closed representative $i:C\to G$ of the fixed subgroup is
supplied. Representation is tested on **all** schemes over the base. The
conclusions are connectedness of the underlying scheme of $C$ and
connectedness of the image of $C(\mathbb C)$ under every algebraic matrix
representation of $G$, in the classical matrix topology.

The adjoint hypothesis gives the simple roots as a permuted basis of the
torus character lattice, so the fixed torus is connected. The substantive
geometric step is to control the components outside this torus, for example
by reducing fixed elements to the torus via fixed Weyl representatives.
For the matrix conclusion, smoothness in characteristic zero allows the
use of `DualModelConstruction.isConnected_range_rationalMatrix` on $C$.
A result about the centralizer of the **neutral** fixed subgroup alone
does not identify that subgroup with the full equalizer. This module states
the connectedness result without proving it.
