# Integral twisted series of a geometric cameral lift

`Langlands.Ngo.DeltaCodimension.cameralSeries` proves
[`CameralSeriesStatement`](CameralLabel.md). Let $a$ be a quotient arc
with nonzero generic discriminant, $x$ its given geometric cameral lift
and $\pi$ its inertia homomorphism. For the specified inertia element
$\sigma$ put $w=\pi(\sigma)$, $\ell=\operatorname{ord}(w)$ and
$\zeta=\xi^{|W|/\ell}$. The proof works for every
[`KummerSeries`](KummerSeries.md) $E$ at this level with this rotation.

## Descent of the lift

`Local.cameralMonodromyOfRegularArc` gives an open kernel and identifies
$\langle w\rangle$ with the image of $\pi$, since $\sigma$ acts by the
primitive rotation $\xi$ at level $|W|$. Thus the image has order $\ell$.
The characteristic hypothesis makes $|W|$ invertible by `weylOrderUnit`.
Now `Local.tameFactorization` gives a root $u^\ell=t$ whose stabilizer
is the kernel of $\pi$. Inertia acting trivially on all such roots fixes
$u$, hence fixes every $x(p)$ by `Local.mem_ker_monodromy_iff`.

By `toralAlgebra_finite`, every toral polynomial $p$ is integral over
the Weyl invariants. On that subalgebra $x$ agrees with $a$ followed by
the inclusion of $k[[t]]$ in the geometric generic fibre. Applying
`IsIntegral.map_of_comp_eq` to this square proves that $x(p)$ is integral
over $k[[t]]$. Together with the fixed point condition, `E.image` now
puts $x(p)$ in the image of `E.embed` for every $p$.

Since `E.embed` is injective and respects constants, its inverse on its
image gives a $k$-algebra map $g$ from the toral algebra to $k[[u]]$
with $x(p)=E.\mathrm{embed}(g(p))$. Restrict $g$ to the degree-one
generators $k\otimes_{\mathbb Z} X$ and take coefficient $j$ to get a
linear functional $y_j$. On each character $\lambda$, `toralArc y` and
$g$ have the same coefficients $y_j(1\otimes\lambda)$. The equality
extends to every polynomial by `toralAlgHom_ext`.

## The twist and the root orders

Write $p_\lambda$ for the linear function of a character $\lambda$.
Applying `Local.monodromy_spec` to $p_{w^{-1}\lambda}$ gives
$$
\sigma(x(p_{w^{-1}\lambda}))=x(p_\lambda).
$$
Substitute the series, use `E.rotate`, cancel the embedding and compare
coefficients to obtain
$$
\zeta^j y_j(1\otimes w^{-1}\lambda)=y_j(1\otimes\lambda).
$$
By `Local.lieAction_apply` the left hand side evaluates
$\zeta^j w y_j$ on $1\otimes\lambda$. These tensors span, so the equality
is exactly the `twistedArcs` condition.

Finally the nonzero discriminant remains nonzero in the geometric generic
fibre. By injectivity of `E.embed` and `rootDiscriminant_val`, the product
of all root series in $k[[u]]$ is nonzero. For each root take $m_i$ to be
the order of its series. `PowerSeries.coeff_of_lt_order_toNat` gives
vanishing below $m_i$, and `PowerSeries.coeff_order` gives nonvanishing at
$m_i$. Evaluating the linear coefficients on the roots turns these into
the two conditions on `rootForm` in `cartanStratum`.
