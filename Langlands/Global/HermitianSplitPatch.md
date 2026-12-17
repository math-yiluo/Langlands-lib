# Joining a scalar and a conjugated similitude along an idempotent

Let $D$ be an algebra over a commutative ring $R$ and let $e\in R$ be
idempotent. Write $f=1-e$. Given involutions $\sigma,\tau$ on $D$,
`IsFrameConjugacyOn` for $f$ and an algebra automorphism $c$ means
$f c(\sigma x)=f\tau(c x)$ for every $x$. These identities are preserved
under composition and inversion.

A source of such automorphisms is the adjoint identity of `HermitianLineUnitary`.
If $\sigma(x)a=a\tau(x)$ and $f\sigma(w)w=fa$ for a unit $w$,
`IsFrameAdjoint.conjugacyOn` proves the identity **from** $\tau$ **to**
$\sigma$ for $x\mapsto wxw^{-1}$. The proof multiplies both sides on
the left by $\sigma(w)$ and on the right by $w$, and applies the two
identities.

Suppose now $c$ intertwines $\sigma$ with $\tau$ on $f$, and take units
$x\in D^\times$, $r,u\in R^\times$ with $x\sigma(x)=r$ and
$u^2=1+e(r-1)$. Then `framePatchUnit` gives the unit
$$y=eu+fc(x).$$
The formula for its inverse uses $u^{-1}$ and $x^{-1}$ since the two
idempotents are orthogonal. `IsFrameConjugacyOn.patch_similitude` proves
$y\tau(y)=r$ by multiplying on the two summands, using $eu^2=er$ and
the intertwining identity. The displacement from one splits in the same
way by `framePatch_sub_one`.
