# Proof of the z-pair cochain formula and its central restriction

`zPairCorrection` proves `ZPairCorrectionStatement`. We use the convention
of Kaletha, *Covers of reductive groups and functoriality*, Remark 4.5.2
and the proof of Proposition 4.5.1 (arXiv:2209.14357v2, pp. 65 and 67).
The two hypotheses `ZProjectionStatement` and `ZParameterStatement` of the
statement are used only through their first conjuncts: `project d` satisfies
`IsProjection d`, and `ξ.parameter` satisfies `ξ.Induces`. The proof uses
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The quotient by the target section is central

The private lemma `central_quotient` is pure group theory. For a source
section value $x=e(w)$ and a target section value $s=s(w)$, set
$y=\xi(x)s^{-1}$. The two Weil projections agree (`ξ.isMap.over` and
`d.s_over`), so $y$ lies in the target kernel. Given $k$ in the source
kernel, take $h=x^{-1}kx$. Both $s$ and $\xi(x)$ intertwine the images of
$h$ and $k$, by the pinning compatibility hypothesis and by `ξ.isMap.restrict`
respectively. Consequently $y$ commutes with `d.i k`. It commutes with the
image of `d.new` as well, since `d.new_range` identifies that image with the
centre of the target kernel, and by `d.generate` these two subgroups
generate the kernel. Hence $y$ is central and `d.new_range` gives
$y=\operatorname{new}(r(w))$.

## The cochain

The private lemma `section_cochain` chooses these $r(w)$, so that
$\xi(e(w))=\operatorname{new}(r(w))\,s(w)$. Because `d.new` is a closed
embedding (`d.new_closed`), continuity of $w\mapsto \xi(e(w))s(w)^{-1}$
gives continuity of $r$, and injectivity gives uniqueness of its values.

Now multiply two such factorizations. The private lemma `factor_set` does
the bookkeeping. Conjugation by $s(w)$ acts on the new centre by the
specified Galois action (`RespectsGalois`). On the other hand, mapping the
section product through $\xi$ gives the image of the old central factor
followed by $\xi(e(wv))$. `d.agree` identifies the old factor with the image
under `d.new` of the pullback $t_1$ of $t$ along the projection, which is
the label `adjointCocycle (zCentreMap K Z) t`. Cancelling $s(wv)$ and using
injectivity of `d.new` yields
$$r(w)\,{}^{w}r(v)=t_1(q(w),q(v))\,r(wv).$$
Inverting gives exactly the cochain condition for $u_1=r^{-1}$. This
$u_1$ satisfies the required factorization, and any other cochain with the
same factorization has the same values, which proves existence and
uniqueness.

## The restriction to the central torus

Let $u_1$ satisfy the factorization. `ξ.Induces ξ.parameter`, applied to
$e(w)$, says that `ξ.parameter w` is the projection of `ξ.component (e w)`.
By the factorization, that component is
$\operatorname{new}(u_1(w)^{-1})\cdot i(1)$, so `IsProjection d (project d)`
evaluates the projection to `pull (inclusion K Z)` of the character of
$u_1(w)^{-1}$. Hence the restriction of $u_1(w)$ is the inverse of
`ξ.parameter w`.

For the toral expression the private lemma `restrict_descends` evaluates
$z=f^*k\cdot l^*u_1/f^*r$ on each lattice element $i(a)$ of the central
torus: $fi=0$ kills both base factors, and $li=\mathrm{inclusion}$ turns the
middle factor into the restriction of $u_1$. Thus the cocycle $z^{-1}$
restricts on the central torus to `ξ.parameter`. Applying the naturality
hypothesis of the pairing $A$ to $z^{-1}$ gives
$A(z)(\mathrm{emb}(b))^{-1}=$ `ξ.lambdaH P .prime b`, since the prime
convention leaves the toral pairing unchanged. Inverting proves the first
equality. The second follows because the renormalized convention is the
inverse of the prime one by definition, so both sides agree definitionally.
