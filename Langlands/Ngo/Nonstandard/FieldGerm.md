# Residue pullback and the action on geometric germs

The generic representation used in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §7.7, proof of Proposition 7.7.4, can be studied on
ordinary stalks. This module derives a pro-étale comparison between
[pullback on a fibre](ResidueMonodromy.md) and the
[residue action by transport of geometric germs](../../AlgebraicGeometry/CondensedQbarGalois.md).

Let $t:T=\operatorname{Spec}\Omega\to B$ be a geometric point with
$\Omega$ algebraically closed and let $N$ be a module over the condensed
$\overline{\mathbf Q}_\ell$ coefficient ring on $B$. For a weakly étale
$V\to B$, a section $m$ of the underlying sheaf over $V$ and a lift
$b:T\to V$ of $t$, `fieldGerm` is the image of $m$ in the field fibre.
It uses the adjunction unit, restriction to the lift and the comparison
for forgetting the module structure. For an endomorphism $a$ of $T$
over $B$, `fieldPull_germ` sends this vector to the one for $b\circ a$.

The proof identifies field vectors with abelian global sections via
evaluation at the terminal object. By naturality, the vector of a germ
corresponds to the abelian germ followed by the forgetful comparison.
Express the vector as [the value of a module section](FieldSections.md).
Then [restriction over the base](SectionOver.md) identifies pullback of
this module section with restriction of the abelian germ, which amounts
to precomposing the lift. Injectivity of the terminal-object comparison
returns the equality of vectors.

The same calculation works after transporting the field fibre by an
isomorphism, provided the forgetful comparisons commute with it. For
$x\in B$, use the chosen algebraic closure of $\kappa(x)$. The
comparison for this geometric fibre is the one just used over a field,
with identity change of coordinates. `residuePull_germ` therefore
computes the effect of $\sigma\in\operatorname{Gal}(\overline{\kappa(x)}/\kappa(x))$
by precomposition with $\operatorname{Spec}\sigma$.

Finally, assume the underlying space of $B$ is Noetherian. For every
representation $\rho$ satisfying `IsCondensedQbarGaloisAction`,
`residuePull_eq_action` gives
$\operatorname{residuePull}(x,\sigma,N,z)=\rho(\sigma)z$ for every
vector $z$. Indeed [geometric specialization](../../AlgebraicGeometry/CondensedQbarSpecializationProof.md)
represents $z$ by a germ, and the defining property of $\rho$ transports
this germ by the same site map.
