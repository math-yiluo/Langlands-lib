# Simultaneous interpolation on finite-dimensional images

`Langlands.Stabilization.Spectral.finiteRankSeparation` proves
[`FiniteRankSeparationStatement`](FiniteRankSeparation.md) for independent
universes of the algebra, the modules and the index set.

## Proof

First consider a single simple $A$-module $M$ on which $b\in A$ has nonzero
finite-dimensional image $S$. An $A$-linear endomorphism $T$ commutes with $b$,
so it preserves $S$. Restrict $T$ to $S$ and take an eigenvector $w\ne 0$
with eigenvalue $z\in\mathbb C$. Every vector of $M$ has the form $aw$ by
simplicity. Thus $T(aw)=aT(w)=zaw$, proving `scalar_of_finiteAction`.

Now take the finite family $(M_i)$ of the statement. Write any $A$-linear
endomorphism of $\prod_i M_i$ in blocks by composing with the coordinate
inclusions and projections. A nonzero off-diagonal block would be an
isomorphism of inequivalent simple modules. Each diagonal block is a scalar
by the first argument. It follows that every operator acting componentwise
by complex linear maps $P_i$ commutes with every $A$-endomorphism of the
product. The product is semisimple. Apply `jacobson_density` to this operator
on the finite union of bases of the images of the $B_i$, each inserted into
its own coordinate. This gives one $a\in A$ acting as $P_i$ on the image of
$B_i$ for every $i$, as asserted in `density_on_images`.

Choose $v_i$ with $B_i v_i\ne 0$ and a linear functional $\ell_i$ with
$\ell_i(B_i v_i)=1$. Use $P_i(x)=\ell_i(x)c_i v_i$. Then the action of $a$
composed with $B_i$ is the rank-at-most-one map
$x\mapsto (\ell_i\circ B_i)(x)c_i v_i$. Its ordinary finite-rank trace is
$(\ell_i\circ B_i)(c_i v_i)=c_i$ by `FiniteRankEnd.trace_rankOne`. This
also works when $c_i=0$.

## Relation to character separation

The motivation is the finite-family argument in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
X.5.4, multiplier lemma (ii), printed pp. 1212–1213. The proof here is
algebraic. It treats finite-rank maps including products $\rho_i(f)U_i$
with the order of X.5.1, p. 1204, whenever these products act on the stated
simple modules and are nonzero. It does not identify a particular family of
adelic convolution operators with such maps.
