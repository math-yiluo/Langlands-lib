# Comparison of ambient centralizers at surviving twists

In *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 153–154, Waldspurger adjusts the transporter at each integral twist and uses common ordinary representatives in (3), followed by the covering representatives in (5)–(6). This module compares the covering groups using the corrected transporters of the integral models.

Take a common source at survivor $i$. At survivor $k$ write $u_k=y_k y_i^{-1}d_k$ for `movement`, with $d_k$ the neutral correction supplied by the comparison of intersected models. The ambient torsion point in Levi coordinates is conjugate to the common source by $u_k$. The correction leaves this point unchanged. For two such points the conjugator is $u_l u_k^{-1}$. In `Attached.conjugates` the twisted conjugation law gives the equation for their rational coordinates after extension to the separable closure.

`Attached.aligned` compares the two ambient connected centralizers over the common rational neutral group. The inclusion square at $k$ factors through the automorphism of the original Levi given by conjugation by $u_k$ over the separable closure. Functoriality of inner automorphisms then gives the desired square by $(u_l u_k^{-1})u_k=u_l$.

`Descent.common_cover` restricts this comparison to the smaller Levi. The comparison for inverse images produces an inclusion into the second ambient simply connected cover of the derived group with the original covering Levi, map and central shift. Consequently the covering Lie vectors and inverse transporter representatives from a single refinement can be used at every attached twist.
