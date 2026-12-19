# Continuation with a common denominator

`Langlands.Endoscopy.SU21.IntertwiningContinuationStatement` specifies
meromorphic continuation of the standard intertwining operator in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §2.7,
p. 60, before Proposition 2.7.4. The registered source is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

Take a quadratic extension $E/F$ of characteristic-zero nonarchimedean
local fields with the module topology on $E$. Fix additive Haar measures
on $E$ and on the trace-zero line and unitary inducing characters
$\chi,\mu$. The assertion gives a single entire scalar function $d$
nonvanishing on $\Re s>0$. For every entire section $f$ of $I(s,\chi,\mu)$
there is a unique numerator $j$ for this denominator satisfying
`IsContinuedImage`. Thus $t\mapsto j_{-t}$ is an entire section of
$I(t,{}^c\chi^{-1},\mu)$, and for every $g$ and $\Re s>0$ one has

$$
 j_s(g)=d(s)\int_E\int_{E_0} f_s(\widetilde w^{-1}n(x,y)g)\,dy\,dx.
$$

The quotient $j_s(g)/d(s)$ represents the continuation. The statement
places no value on this quotient at a zero of $d$. Requiring one
denominator for all sections is motivated by the dilation
$(x,y)\mapsto(ax,a^2y)$ for $a\in F^\times$. It scales the pivot
$x\bar x/2+y$ by $a^2$, so that at infinity the geometric ratio comes
from the inducing character and absolute value. The integral's convergence
and transformation law in its initial half-plane are formulated in
`SU21.Jacquet`.
