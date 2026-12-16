# Coheight bounds by lifting strict generalizations

`Langlands.AlgebraicGeometry.productCoheight` proves both inequalities in
[`ProductCoheightStatement`](ProductCoheight.md). The order on scheme points
has $x\le x'$ when $x'$ specializes to $x$, so ascending chains run from a
point to its generalizations.

## Lifting finite chains

The proof uses `add_coheight_le_of_lift` for a relation $R$ between two
preorders. Suppose that whenever $R(a,b)$ holds, the coheight of $b$ is at
least $c$, and every step $a<a'$ lifts to a step $b<b'$ with $R(a',b')$.
Then

$$
c + \operatorname{coht}(a) \le \operatorname{coht}(b)
\qquad\text{whenever } R(a,b).
$$

Indeed, for each finite strict chain of length $n$ starting at $a$, induction
on the chain gives $c+n\le\operatorname{coht}(b)$. A singleton uses the
assumed bound. For a longer chain, lift its first step, apply the induction
hypothesis to the remaining chain at $b'$, and use
`Order.coheight_add_one_le` to account for the lifted step. The lengths have
supremum `Order.coheight a` by `Order.coheight_eq_iSup_head_eq`. The singleton
ensures this family is nonempty, so `ENat.add_biSup'` moves addition by $c$
through the supremum. Both $c$ and the coheights may be infinite.

## A flat family

For a flat morphism $p:X\to Y$, first take $R(y,x)$ to mean $p(x)=y$ and
$c=0$. `Flat.generalizingMap` lifts a generalization. If the lift admitted a
specialization in the reverse direction, continuity of $p$ would give one
on the base, contradicting strictness there. This proves
$\operatorname{coht}(p(x))\le\operatorname{coht}(x)$.

Now fix $y=p(x)$ and let $i:X_y\to X$ denote the fibre inclusion. Take
$R(a,b)$ to mean $i(a)=b$. By `Scheme.Hom.fiberHomeo`, every such $b$ maps
to $y$, so the first application gives the uniform lower bound
$c=\operatorname{coht}(y)$. The embedding $i$ preserves and reflects
specializations, hence takes strict steps to strict steps. Applying the
chain bound at `p.asFiber x` gives the first inequality, since this point
maps to $x$.

## A product over a field

Let $f:P\to X$ and $g:P\to Y$ exhibit the pullback of $X$ and $Y$ over
$\operatorname{Spec} K$. For $z\in P$ put $x=f(z)$ and let $i:P_x\to P$
be the fibre inclusion. The projection $f$ is flat by base change from
$Y\to\operatorname{Spec} K$. Pasting the fibre square with the product
square shows that $g\circ i$ is the base change to $Y$ of
$\operatorname{Spec}\kappa(x)\to X\to\operatorname{Spec} K$. This map to
the spectrum of a field is also flat. The point `f.asFiber z` maps to
$g(z)$ under $g\circ i$, so the two flat bounds give

$$
\operatorname{coht}(f(z)) + \operatorname{coht}(g(z))
\le \operatorname{coht}(f(z)) + \operatorname{coht}(z_x)
\le \operatorname{coht}(z),
$$

where $z_x$ denotes `f.asFiber z`. This argument applies to any point of
the given pullback, with no restriction on its residue field.
