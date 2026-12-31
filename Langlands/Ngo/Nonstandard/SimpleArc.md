# Simple zeros on a smooth affine chart

This local algebra criterion is used to express the transversality test in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.7.1 and 8.6.6, by an open condition. It applies to a smooth ring map $A\to R$ and any $a\in R$.

The open `SimpleArc.locus` in $\operatorname{Spec} R$ is the union of $D(a)$ with the opens $D(d a)$ for all $A$-derivations $d:R\to R$. For a field-valued point $x:R\to Ω$, `mem_locus` identifies membership with existence of an arc $g:R\to Ω[[T]]$ whose constant term is $x$, whose restriction to $A$ is constant, and for which $g(a)$ has order less than two.

* For a point of $D(a)$ take the constant arc. For a point of $D(d a)$, `integrate` lifts $r\mapsto r+d(r)T$ modulo $T^2$ to a homomorphism into $R[[T]]$. The Leibniz rule makes the truncated formula multiplicative. Formal smoothness gives the lift because completeness for $(T)$ implies completeness for $(T)^2$ by cofinality. Apply $x$ coefficientwise.
* If an arc witnesses the order bound and the constant term vanishes, its linear coefficient defines an $A$-derivation into $Ω$ nonzero on $a$. For `detect`, split the surjection from a free module onto the projective module of relative Kähler differentials. If all coordinate functionals on the image of $\mathrm d a$ vanished after applying $x$, so would the linear functional induced by the field-valued derivation. A nonvanishing coordinate gives the required derivation on the chart.

The argument makes no choice of a uniformizer in the source chart and works in positive characteristic.
