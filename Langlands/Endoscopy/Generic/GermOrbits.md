# Completing the orbit family of a character germ

`GermOrbitsStatement` isolates a choice of orbital distributions for the local character expansion used in AGIKMS, Appendix D.3, towards Theorem D.1.2. This is an internal step in preparing the inputs of `HoweModelStatement`.

Let a locally compact group with Haar measure $\mu$ act on a topological vector space over a nonarchimedean local field. Suppose an invariant set $N$ has finitely many orbits. A finite family $x_a$ in $N$ has common assigned dimension $d$, and every point of $N$ outside its orbits has strictly smaller assigned dimension. Assume that every point in $N$ has a quotient orbital distribution and satisfies `OrbitModulus` at its assigned dimension. Fix a distinguished index $a_0$ and a particular quotient orbital distribution $R_0$ there.

For any representation index type $I$, there exists a `CharacterGerm` of dimension $d$ with regular distribution $R_0$ at $a_0$. Its lower representatives cover the remaining orbits exactly once. The lower dimensions agree with the assigned dimensions of the representatives. Both families carry quotient orbital distributions and satisfy `OrbitModulus` at their respective dimensions. The regular family need not have distinct orbits. The conclusion imposes no character expansion or coefficient values.
