# Transport on a single orbit of places

This is an explicit cochain calculation for the Shapiro step in Tate's
construction, recalled in Kaletha, *Global rigid inner forms* (2018),
§3.1. The formula is derived using left cosets and the inhomogeneous
multiplicative cocycle convention of `NormalizedTwoCocycle`.

For an injection $\delta:D\to G$, `TateSection` chooses $r_w\in G$
representing each coset $w\in G/\delta(D)$ with $r_{[1]}=1$. Define
$d(g,w)\in D$ by

$$
r_w\delta(d(g,w))=g r_{g^{-1}w}.
$$

Injectivity gives the composition law
$d(gh,w)=d(g,w)d(h,g^{-1}w)$ and $d(\delta(a),[1])=a$.
For a $G$-module $A$ and a normalized cocycle $l$ of $D$ in $A$ with
the restricted action, `two` is the function

$$
L(g,h)_w=r_w l(d(g,w),d(h,g^{-1}w)).
$$

Substituting the composition law into the cocycle equation proves
`two_cocycle`. Restriction to $D$ followed by evaluation at $[1]$
recovers $l$ exactly. The same calculation in degree one transports a
cochain witnessing equivalence of local cocycles (`two_congr`).

For a global cocycle $c$, `adjust` gives the correction

$$
k(g,w)=c(g,r_{g^{-1}w})/c(r_w,\delta(d(g,w))).
$$

When $l$ is the restriction of $c$, `adjust_spec` gives
$c(g,h)k(gh,w)=k(g,w)\,g(k(h,g^{-1}w))L(g,h)_w$. After clearing
denominators the proof uses the cocycle equation at the triples
$(g,h,r_{(gh)^{-1}w})$, $(r_w,\delta(d(g,w)),\delta(d(h,g^{-1}w)))$
and $(g,r_{g^{-1}w},\delta(d(h,g^{-1}w)))$.
The correction is $1$ on the restricted identity coset. Thus the
correction can be used without changing the specified local component.
