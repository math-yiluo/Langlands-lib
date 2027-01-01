# Finite index from sequences of Picard points

`picardModelIndex` proves [`PicardModelIndexStatement`](PicardModelIndex.md).
The lattice lift $l$ comes from the setup preceding Proposition 3.4.1 in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4, p. 43.
The result here concerns the image of that lift in the geometric component
group of a given finite-field model.

Let $K=\bar k$, write $P$ for the local Picard functor and put $B=J_K$.
The proof uses the composite
$$
 f:P(K)\xrightarrow{\rho_K} B(K)\xrightarrow{\beta} J(K)
   \xrightarrow{c} D,\qquad D=J(K)/J^0(K),
$$
where $\beta$ identifies the two descriptions of geometric points and
$c$ is `componentProjection`. The hypothesis on $\rho_K$ and surjectivity
of $c$ give surjectivity of $f$. By `MonoidHom.map_range` the subgroup in
the conclusion is $H=(f\circ l)(\Lambda)$.

The lemma `finite_index` reduces the claim to a test on sequences.
If $D/H$ were infinite, we could choose a sequence of distinct cosets and
lift it to a sequence $x_i$ in $P(K)$. For any factorization
$x_i=l(j_i)y_i$, the elements $f(y_i)$ still represent those distinct
cosets. It therefore suffices to find such a factorization with only
finitely many values of $f(y_i)$ for every sequence $x_i$.

By the second part of [`picardSequence`](PicardSequenceProof.md), we can
take $y_i$ to be the evaluations of a single $z\in P(R)$, where
$R=\prod_{i\in\mathbb N}K$. Since $R$ and $K$ are reduced, naturality
along each coordinate projection $R\to K$ identifies $\rho_K(y_i)$ with
the corresponding evaluation of $\rho_R(z)\in B(R)$.

The lemma `finite_components` applies to this $R$-point. The scheme $B$
is locally of finite type over $K$, hence locally Noetherian. Its connected
components are [open](../../AlgebraicGeometry/LocallyNoetherianConnectedComponentOpenProof.md),
so $\pi_0(B)$ is discrete. The continuous composite
$$
 \operatorname{Spec} R\xrightarrow{\rho_R(z)} B\longrightarrow\pi_0(B)
$$
has finite image because its source is quasi-compact. That image contains
the components of all the evaluations, since each projection $R\to K$
gives a point of $\operatorname{Spec} R$. This argument requires no
quasi-compactness assumption on $J$.

Finally, [`pointComponents`](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md)
gives a bijection $e:D\simeq\pi_0(B)$ sending $f(y_i)$ to the component
of $\rho_K(y_i)$. Injectivity of $e$ transfers finiteness back to the
values of $f(y_i)$, proving that $H$ has finite index in $D$.
