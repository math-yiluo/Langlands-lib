# Unramified Frobenius coordinates

`UnramifiedSplittingStatement` gives the group-theoretic splitting used
in Lemaire–Mœglin–Waldspurger, *Le lemme fondamental pour l'endoscopie
tordue*, §2.6, in the matrix coordinates of `Data.EndoscopicDatum`.

Take a nonarchimedean local field of characteristic zero. Write $W$ for
its Weil group, $d$ for the integer degree (geometric Frobenius has
degree one), and $I$ for its inertia subgroup. In the chosen matrix
model assume that the extension $\mathcal G'$ contains $(1,i)$ for all
$i\in I$. Its kernel over $W$ is the matrix subgroup $\widehat G'$
called `D.dual`. For every degree-one element $\tau$ there is a lift
$(h,\tau)$ to $\mathcal G'$. For **each** such lift the statement gives
the continuous homomorphic section
$$
 s(w)=(h^{d(w)},w)
$$
and a homeomorphism with $\widehat G'\times W$ whose inverse takes
$(x,w)$ to $(x h^{d(w)},w)$. It spells out the semidirect product law
in these coordinates. In particular, $(x,i)(h,\tau)^n$ has coordinates
$(x,i\tau^n)$, as in §2.6.

The action in these coordinates is conjugation by $h^{d(w)}$. For a
noncommutative dual group one must select a lift giving the prescribed
pinned Frobenius action to identify this product with the pinned
L-group. For a toral datum the dual group is abelian. The final clause
asserts that conjugation on it by any element above $w$ agrees with this
action, so the lift does not affect the action. This concerns the
extension on the dual side. Character and transfer-factor normalizations
on the original groups are separate conditions.
