# Galois actions on geometric fibres and fixed specialization images

For $x\in X$ let $\bar x$ be the geometric point given by the chosen
algebraic closure of $\kappa(x)$. `ResidueGalois X x` is the group of
automorphisms of this closure over $\kappa(x)$. An automorphism $g$ sends
a lift $a$ of $\bar x$ to $a\circ\operatorname{Spec}(g)$. This defines
`residueGaloisPointMap` on the small pro-étale site. With the multiplication
$gh=g\circ h$, applying $h$ and then $g$ gives the action of $gh$.

`CondensedQbarGaloisStatement` concerns a prime $\ell$ and a scheme $X$
with Noetherian underlying space. On the geometric fibre of every
pro-étale module over the condensed $\overline{\mathbf Q}_\ell$ coefficients,
there is a unique linear representation induced by transport of germs along
these point maps. Module morphisms intertwine these representations.
Every geometric form induced by an alternating coefficient pairing is
invariant. This is a statement about abstract group actions, without a
continuity assertion.

For $X=\operatorname{Spec} R$ with $R$ strictly henselian local and with
Noetherian underlying space, let $t$ be the closed point. For any point
$s$, there is a specialization from the fibre at $t$ to the fibre at $s$
natural in the module. `IsSectionSpecialization` requires that a lift of
$\bar t$ and its image over $\bar s$ come from the same section of the
weakly étale object over $X$. The representation at $s$ fixes every vector
in the image of this specialization.

This is a coefficient calculation for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.6.1, printed pp. 125–126, and Lemma 7.7.5, p. 130.
The specialization from the closed fibre on a strictly henselian base
supplies fixed vectors for the Galois representation at a general point.
Applying it to the Tate spaces requires a separate comparison with the
geometric groups.
