# Unfolding the pivot at a fixed column block

This is a consequence of the normalized unipotent pairing in `PairingMeasure` and the Weil formula in `EqualRankZetaUnfolding`. It applies these identities to the pivot kernel of `RectangularExchangeWeakIntegral`.

Write $r=m+1$ and $c=d+1$. For a fixed $r$ by $c$ matrix $X$, put $A(g,X)=\operatorname{diag}(1_c,g)\operatorname{lower}(X)w_{c,r}$. The function `rectangularExchangeQuotientIntegrand` on $N_r\backslash G_r$ has value

$$W(A(g,X))W'(g)|\det g|^{c/2-s}.$$

Here $W$ has the standard character and $W'$ its inverse. Left multiplication of $g$ by $u\in N_r$ inserts $\operatorname{diag}(1_c,u)$ on the left of $A(g,X)$. The superdiagonal sum of this block matrix equals that of $u$. This proves character cancellation and descent.

In `rectangularExchangeMellin_eq_quotient`, take $W$ from the second vector and $W'$ equal to the conjugate Whittaker function of the first representation's test vector $t$. The first factor in the original pivot integral uses the smooth pairing functional $b(t,\cdot)$. At $ug$, invariance brings the first coefficient to $b(\pi_1(u)\pi_1(g)t,v_1)$. The second coefficient supplies the standard character of $u$. Integration against the normalizing measure on $N_r$ therefore gives $\ell_1(v_1)W'(g)$. Weil integration for compatible measures gives the quotient identity. The hypothesis $\ell_1(v_1)\ne0$ lets the proof recover absolute integrability of the descended function from that of the original kernel.

For $c=1$, `adjacentExchangeColumnIntegral_eq_quotient` uses the actual smooth dual of the admissible first representation. Irreducibility and supercuspidality of that representation and a compact scalar cover for the second Whittaker coefficient supply pivot convergence by `rectangularExchange_integrableMellinKernel`. The identity retains the outer column integral, the character $\psi(-X_{r,1})$ in one-based indices, and its original rectangular measure. The conclusion about absolute convergence concerns the inner integral for each fixed column.
