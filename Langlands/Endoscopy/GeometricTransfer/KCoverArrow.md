# Projection of a torus lift to a character presentation

Let $A\subset T$ be described by a presentation of its geometric characters. For a torus homomorphism $f:U\to T$ the complex $[U\to T/A]$ maps to $[T\to T/A]$ by $f$ and the identity. `Presentation.LiftMap` writes $f$ on characters. Its `arrow` uses the restriction of that map to characters of $T$ trivial on $A$. This construction is motivated by the comparison of relative terms on different real components in Mœglin–Waldspurger I.2.3, where the simply connected cover enters through the choice of a transporter.

Given an $A$-cocycle $c$, `Lift` consists of a locally constant $U$-cocycle $e$ and a geometric point $v$ of $T$ such that $f(e_g)=c_gv^{-1}g(v)$ for every Galois element $g$, viewing $c_g$ in $T$. The pair of $e$ and the image of $v$ in $T/A$ is a cycle since restriction to the relation lattice kills $c_g$. Its projection to the presentation complex is the image of $c$ times the boundary of $v$.

For finite free character lattices and locally constant $c$, `Lift.pair` evaluates this pair against the pulled-back Weil variation at minus one. Naturality gives the evaluation in the presentation complex. Removing the boundary there and using the character comparison identifies the result with the phase character on $[c]$. In particular this evaluation does not depend on the choice of lift.
