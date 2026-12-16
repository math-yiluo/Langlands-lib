# Power series on a tame Kummer cover

Goresky–Kottwitz–MacPherson, *Codimensions of root valuation strata*,
§§4.1–4.2, p. 6, use the extension $k((u))/k((t))$ with $u^\ell=t$
and the rotation $u\mapsto\zeta u$. Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §5.7, p. 102, uses the extension of the valuation
normalized by $v(t)=1$ to evaluate roots at a geometric cameral lift.

`DiscIntegral` tests integrality over $k[[t]]$ in the chosen separable
closure. For $\ell>0$ and $z\ne0$, `HasScaledOrder ℓ m z` means that
both $z^\ell/t^m$ and $t^m/z^\ell$ are integral. This is the unit test
for $v(z)=m/\ell$. In Kummer coordinates it says exactly that the
order of the series in $u$ is $m$.

`KummerSeriesStatement` gives a `KummerSeries` for each level invertible
in the algebraically closed ground field and each inertia element acting
by a prescribed primitive rotation there. It embeds $k[[u]]$ in the
separable closure, identifies the base inclusion with expansion, and
multiplies coefficient $j$ by $\zeta^j$ under rotation. Its image is the
set of integral elements fixed by every inertia element acting trivially
on the $\ell$-th roots of $t$. The order comparison is part of the
statement.

This form of the coordinate assertion combines the integral coordinates
of `Langlands.LocalField.TameLaurent` with Galois correspondence. The
primitive rotation gives $\ell$ distinct conjugates of a root of
$U^\ell-t$. Adjoining that root therefore gives a field of degree
$\ell$, and all the other roots differ from it by constants. In this
field the integral closure identifies with the series ring, whose unit
criterion gives the stated valuation comparison.
