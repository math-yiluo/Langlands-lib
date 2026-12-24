# A common scalar for the asymmetric Weil inversion signs

Mœglin–Waldspurger I.2, printed p. 30, give a product of coroots
at $-1$ for positive inversions in one of the two asymmetric orbits.
The following scalar calculation concerns the ratio of two such products
in the descent comparison of I.6.3(13). It takes the coroot multiplicities
as numerical inputs specified by the formulas below. Identifying these
multiplicities in a root datum is a separate step.

Let $m$ indicate multipliability, $x$ be a nonzero complex number, and
$n$ be $-1$ if $m$ and $1$ otherwise. The ambient exponent $a$ is $2$
if $m$ and $1$ otherwise. The endoscopic exponent $e$ is $a$ at $x=1$,
$1$ if $m$ and $x=-1$, and zero elsewhere. Write $s(x)=(-1)^a/(-1)^e$.
This sign is unchanged by inversion. At either sign $x=\pm1$ we have
$s(x)x=1$. Thus $s(x)x$ can never be $-1$, since squaring that equality
would force $x^2=1$.

Consequently $f(x)=(1+s(x)x)/2$ is a unit. It equals one at either sign,
and clearing denominators gives $f(x)/f(x^{-1})=s(x)x$. With $t=x^n$,
use $f(t)$ as common factor on the opposite copy and $f(t^{-1})^{-1}$
on the original copy. Put $v=f(t^{-1})$ on the opposite copy and $v=1$
on the original. `copy_formula` checks all four cases of the copy flags
$c,d$ at a place and its inverse translate. The common factor for a change
of copy, multiplied by $v(c)^{-1}v(d)$, is $s(x)t$ for a change from $c$
opposite to $d$ original and one in all other cases.
