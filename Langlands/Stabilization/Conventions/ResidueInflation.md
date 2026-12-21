# Unramified twisting classes

`Langlands.Stabilization.Conventions.ResidueInflationStatement` concerns the
class $\mathbf a$ in Mœglin–Waldspurger I.1.5 and I.6.1 (3). The latter
condition is membership in the image of

$$H^1(\Gamma_F^{\rm nr},Z(\widehat G))\longrightarrow
  H^1(W_F,Z(\widehat G)).$$

Here $\Gamma_F^{\rm nr}$ is the **absolute Galois group of the residue
field**. For the local-field application `weilResidue` is the restriction
of the Galois residue map to the Weil group of the specified algebraic
closure. It uses `Weil.Local.SepClosed.localProjection` and
`Weil.Local.SepClosed.localResidueMap`. No choice of Frobenius lift enters.

## Matrix presentation and comparison

At a place where the group is unramified, use a matrix presentation $L$
of the L-action over $\Gamma_F^{\rm nr}$. `residuePullback` forms the
subgroup of pairs $(g,w)$ with $(g,\pi w)\in L$, where $\pi$ is the
residue morphism. Its dual group and centre are unchanged. A continuous
central cocycle $b$ for $L$ inflates to $b\circ\pi$ in this model.
`classUnramified` requires a continuous central cocycle $a$ for the
pullback and some such $b$ with $a$ cohomologous to $b\circ\pi$. Both
`IsCocycle` and `Cohomologous` are those of `Langlands.Endoscopy.Data`.
The change of representative is multiplication by
$z\,g z^{-1}g^{-1}$ at $(g,w)$, with $z\in Z(\widehat G)$.

The statement asserts that inflation sends cocycles to cocycles, respects
cohomology, and that membership in its image is independent of the Weil
representative. These three assertions apply to any continuous group
homomorphism $\pi$. For the actual residue morphism the statement includes
the trivial class and deduces triviality on inertia. It makes no converse
claim from inertia alone. In particular the definition retains the
continuity requirement over the full residue Galois group.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), I.1.5, printed pp. 8–9 (PDF pp. 36–37), the class
and its cocycle representative, and I.6.1 (3), printed p. 156 (PDF p. 184),
the inflation condition.
`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
