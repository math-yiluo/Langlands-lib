# Realizing a locally constant homomorphism

`Monodromy.realize` constructs a pointed right $D$-torsor with prescribed
monodromy $\rho:\pi_1(X,x)\to D$ over a connected locally noetherian base.
The construction uses the finite image of $\rho$ to obtain a cover and uses
the original group $D$ for the transition function and the torsor.

## The finite action and its transition function

Local constancy and compactness give a finite image. In `orbit`, replace this
image by an equivalent type in the universe of the base. The action by left
multiplication through $\rho$ has open stabilizers, since each stabilizer is
$\rho^{-1}(1)$. Apply `DiscreteActionRealization.ofOpenStabilizers` to this
action and take the finite étale object $Y$ containing a geometric lift $y$
labelled by the identity. The resulting labels $e$ on the fibre satisfy
$$
 e(y)=1,\qquad e(\gamma z)=\rho(\gamma)e(z).
$$

The expression $e(z)^{-1}e(w)$ is invariant under simultaneous transport.
By `Monodromy.extend` on $Y\times_X Y$ it defines a locally constant function
$d$ there. The identity $d_{12}d_{23}=d_{13}$ holds on the geometric fibre
of the triple product by cancellation. `Monodromy.lc_ext` gives this identity
on the triple product, and restriction gives the law for all triples of maps
to $Y$. This supplies a `Transition`.

## Building the torsor

For a surjective étale chart $U\to X$ with transition $d$, a section over
$T$ is a locally constant function $p:T\times_X U\to D$ satisfying
$$
 d(g,h)\,p(i,h)=p(i,g)
$$
for all test maps $i:S\to T$ and $g,h:S\to U$ over $X$. Here each expression
stands for pullback along the indicated pair of maps. The ambient functor is
a sheaf by base change of the sheaf of locally constant functions. The equation
is local by separatedness on the pullback of a covering sieve, so `sections`
is a subsheaf.

Right multiplication uses functions pulled back from $T$. For two compatible
sections $p,q$, the quotient $p(i,g)^{-1}q(i,g)$ is independent of the chosen
lift $g$ and respects restriction. It descends to $T$ by `Monodromy.descend`.
Surjectivity of the projection $T\times_X U\to T$ gives uniqueness. This
proves simple transitivity. The function $d$ with the projections interchanged
supplies the tautological section over $U$ and hence local nonemptiness.

By the cocycle law, the pullbacks of this section along $f,g$ differ by right
multiplication by $d(f,g)$ (`taut_map`). For $U=Y$, take $f=y$ and
$g=\gamma y$. The multiplier is $e(y)^{-1}e(\gamma y)=\rho(\gamma)$, as
required by `HasMonodromy`.
