# Frames and the geometric fibre of a finite étale scheme

This module develops the coordinate calculations behind `HasMonodromy` in
`Langlands.Ngo.Endoscopy.Monodromy`. For sections $a,b$ of a right torsor over
an $X$-scheme $T$, write $[a,b]$ for `coord P a b`. Simple transitivity gives
a unique locally constant function $T\to D$ with $a[a,b]=b$. Uniqueness gives
both $[a,b][b,c]=[a,c]$ and compatibility with restriction. At a geometric
point the coordinate is constant, since the spectrum of a field has one point.

## Detecting locally constant functions

A connected component of a finite étale $X$-scheme $Y$ is open when $X$ is
locally noetherian. It is also closed, so its inclusion followed by the map
to $X$ is again finite étale. A lift $y$ of the geometric point $x$ factors
through its component. By naturality of the fibre functor action, $\gamma y$
factors through that component too. Thus locally constant functions have the
same values at these lifts (`lc_move`). Applying this to a coordinate shows
that two sections agreeing at $y$ also agree at $\gamma y$ (`transport_eq`).

Suppose also that $X$ is connected. Each component surjects onto $X$ and has
a lift of $x$. The fundamental group acts transitively on the geometric fibre
of a connected finite étale scheme. Hence lifts in the same component lie in
the same orbit. This proves two useful facts. A locally constant function is
determined by its values on the geometric fibre (`lc_ext`), and any invariant
function on that fibre extends by assigning its common value to each open
component (`extend`).

## Monodromy from a section

In `section_monodromy`, let $a$ be a section over $Y$ and put $p=a(y)$.
Define $r(\gamma)$ by $a(\gamma y)=p r(\gamma)$. This is locally constant
because evaluation at $y$ is continuous into a discrete fibre. To obtain the
product law, pull $a$ and $a r(\delta)$ back to $Y\times_X Y$ along the first
and second projections respectively. They agree at $(\delta y,y)$, so they
agree at $(\gamma\delta y,\gamma y)$. Freeness gives
$r(\gamma\delta)=r(\gamma)r(\delta)$ in this order, and also $r(1)=1$.

For `unique`, take the product of the two witnessing finite étale schemes.
Their sections agree at the pair of chosen lifts since both give $p$. They
therefore agree at every translate of this pair, where freeness identifies
the two homomorphisms pointwise.
