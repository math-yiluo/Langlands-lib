# Lengths and the one repeated wall

For the sector based at $x$, write $v$ for `ray`, $p=x+d$ for `point`,
$a_i$ for a simple root and $s_i$ for its reflection at level zero. All
coordinates below are relative to $x$. Reflection sends the $a_i$ coordinate
of $p$ to its negative. Any other positive root $a$ gives a coordinate at
$s_i p$ in $(0,1)$ since its reflected root $a'$ is still positive. Thus
only $a_i=0$ separates these points, proving simplicity. Also
$2a(\delta_i)=a(v)+a'(v)\ge a(v)+2$, while $a_i(\delta_i)=0$.
In particular $\delta_i$ is dominant.

The key observation behind `len_shift` is that a monotone triple of real
coordinates cannot cross the same integer level twice. A dominant translation
followed by a step that increases all positive coordinates therefore gives
additive length, including when the second step is another dominant translation.

For $w_i=t s_i$, all coordinates increase from $p$ to $w_i p$. The level
$a_i=2$ separates $p$ from $t p$ but fails to separate $p$ from $w_i p$.
The simple step at $t$ therefore decreases length by one. For $a\ne a_i$
positive, the coordinate of $w_i p$ is $a(v)+a'(d)$, between $a(d)$ and
$2a(\delta_i)+a(d)$, the coordinate of $w_i^2 p$. For $a_i$ the three
coordinates are $a_i(d),2-a_i(d),a_i(d)$. Exactly the reflection $r_i$ at
level one occurs on both legs. This gives `overlap` without enumerating
the separating walls.
