# Fixed groups of automorphisms preserving a maximal torus

Let $G$ be a connected reductive group over an algebraically closed field $k$
of characteristic zero. Let $a$ be an automorphism carrying a maximal torus
$t:T\to G$ onto itself, in the sense of equality of the represented subgroup
functors. Suppose $j:C\to G$ represents the fixed subgroup of $a$ and $C$ is
smooth and affine. `Langlands.GroupScheme.fixedNeutralReductive` proves that
$H=C^\circ$ is connected reductive.

This is the geometric reductivity argument used for the quasi-semisimple case
of Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Theorem 1.1.A(1).
The proof below needs just the invariant maximal torus of the preserved Borel
pair. It imposes no order condition on $a$. It uses smoothness as a hypothesis
and makes no assertion about the centralizer of a maximal torus of $H$.

## The fixed Lie algebra and the torus

Write $L=\operatorname{Lie}(G)$ and $e=da$. The lemma `fixed_iff` identifies
$L^e$ with the image of $\operatorname{Lie}(H)$ in $L$. Indeed, membership in
the fixed subgroup on dual numbers gives the fixed-vector equation. A tangent
vector of $C$ lifts along the smooth inclusion of its open identity component.

The torus splits over $k$. Equality of the ranges of $t$ and $a\circ t$ gives
an isomorphism of their sources over $G$. By functoriality of the differential
and reparametrization of the characters, `maps_root_spaces` shows that $e$
carries each root space into a root space. Injectivity of $e$ preserves
nontriviality of that space.

For a root $r$, `SplitKillingForm` supplies a pair of vectors $u,v$ of weights
$r,-r$ with $[u,v]=H_r$, the tangent vector of the coroot. The identities
$$
  2\kappa(u,v)=\kappa(H_r,H_r)=\sum_s\langle s,r^\vee\rangle^2
$$
show that opposite root spaces pair nontrivially. The integer sum is positive
by its $s=r$ term, and remains nonzero in $k$. The root spaces are lines.
`FixedLieKilling.mem_zero_of_orthogonal` now puts every element of $L^e$
orthogonal to $L^e$ in the zero weight space. That space lies in the image of
$\operatorname{Lie}(T)$. Its elements are semisimple in every algebraic
representation, by restriction to the split torus. This proves
`semisimple_of_orthogonal`.

## Triviality of the unipotent radical

Take a smooth connected closed normal unipotent subgroup $U$ of $H$. In
`nilpotent_ad` the differential of the adjoint representation restricted to $U$
is nilpotent on each tangent vector of $U$. Conjugating by finite Lie coordinates
identifies these endomorphisms with the ambient adjoint operators. Normality
makes the tangent image of $U$ an ideal in $\operatorname{Lie}(H)$, so its
image in $L$ is normalized by $L^e$. By the normalizer lemma of `FixedLieKilling`,
this image is orthogonal to $L^e$ (`orthogonal_of_normal_unipotent`).

Consequently every element of this tangent image is semisimple. A tangent
vector from a unipotent group with semisimple image vanishes in $L$, as one
sees in a faithful matrix representation. The tangent map of the composite
monomorphism $U\to H\to G$ is injective. A nontrivial connected affine
subgroup of finite type would have a nonzero tangent vector by
`Lie.exists_tangent_ne_zero_of_range_ne_bot`. This contradiction proves
triviality of the unipotent radical over $k$, which suffices over an
algebraically closed field.
