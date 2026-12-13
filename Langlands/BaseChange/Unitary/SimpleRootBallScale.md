# Scaling on a root ray by a field unit

The two-step translation in Casselman (1980), *The unramified principal series of p-adic groups I*, §1, p. 390, (10), calls for a separate construction on the first odd shell. This module derives the needed identity directly from character orbits.

For an acting split torus and nonzero character $a$, `Scaled` specifies the effect of a unit $v$ on a point $x$ by testing conjugation after every pullback on which $v=a(s)$. The orbit extension of a root point supplies a value at $v$. The faithfully flat, quasi-compact character map permits checking equality and membership in the represented subgroup on such lifts. Stability under the torus and uniqueness give the homomorphism `exists_scale`.

Suppose $\langle a,ν\rangle=2$. On the square cover $r^2=v$, conjugation by $ν(r)^{-1}$ acts by $v^{-1}$ on the $a$-group and by $v$ on the $-a$-group. For $p x q=w$ with $w$ normalizing the torus and $w^{-1}ν=ν-2c$, conjugating all three factors gives $w c(v)$. The identity descends by `square_ext` to `scaled_pair`. Also, conjugating the $v^{-1}$-scaled point by $ν(v)$ gives the $v$-scaled point (`scaled_step`). The square cover is used by faithfully flat descent, which allows characteristic two and requires no square root in the field.
