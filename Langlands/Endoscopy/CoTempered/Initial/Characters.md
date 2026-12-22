# Distinguishing a Weil class and a length by a block character

`InitialOrdinary.matchLabel` compares products of the character of a simple Weil representation and the character of an irreducible algebraic representation of $\mathrm{SL}_2$. This is an elementary identification used in the packet comparisons of `StarInitialRows`.

Set the Weil element equal to the identity. For $s\ge 1$ the trace of the length-$n$ factor at $\operatorname{diag}(s,s^{-1})$ lies between $s^{n-1}$ and $n s^{n-1}$, by the explicit diagonal entries. If the two lengths were $n<m$ and the first Weil dimension were $a$, then $s=an+1$ would make the second trace, weighted by its positive Weil dimension, strictly larger than the first weighted trace. The equality at the identity gives positivity on both sides. Applying the bound in both directions proves equality of lengths.

Evaluating at the identity of $\mathrm{SL}_2$ and cancelling this positive length gives equality of the Weil characters. Character rigidity for semisimple representations gives an equivalence. The two singleton constituent multisets therefore agree, and injectivity of the chosen names gives the desired equality.
