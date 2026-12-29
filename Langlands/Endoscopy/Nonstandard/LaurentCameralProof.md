# The torus of a Laurent chart in cameral coordinates

`laurentCameral` proves `LaurentCameralStatement`. The proof compares
Galois actions one automorphism at a time, so no choice of a homomorphism
to the semidirect product is needed.

Take a cameral torus over the regular field parameter using `cameralTorus`.
Use `cameralLattice` in the given frame at the specified lift. Fix a Galois
automorphism $\tau$. By `ToralChart` and `leviWeyl_univ`, the action in the
original chart is the action on weights of $w a$, where $w$ belongs to the
Weyl group and $a$ is the prescribed outer action of $\pi(\tau)$. The same
chart gives $X(w a\chi)=\tau(X(\chi))$.

The lemma `toral_lift` checks the resulting equality of morphisms on the
split Cartan. On linear functions it is exactly
$\tau(X(a^{-1}\chi))=X(w\chi)$. These functions determine maps from the
symmetric algebra. The second projection of the pullback is fixed because
the automorphism is over the disc. By naturality of the twisted chart and
the frame law, this equality says that Galois acts on the lift by the
**inverse** Weyl element in the original frame. The lemma
`galois_char_of_move` applies `coordinate_descent` and `coordinate_change`
to this single translation. Hence the Galois action on the lattice of the
cameral torus in the chosen chart is again the weight action of $w a$.

Finally `iso_of_action` uses fullness of the absolute character functor
in both directions, as in `TorusRealizationProof`. Equality of the two
lattice actions makes both linear maps equivariant. By `torusHom_ext`
the two field homomorphisms are inverse since the composites fix every
absolute character. Pullback by the inverse of the resulting isomorphism
takes the original chart to the cameral chart.
