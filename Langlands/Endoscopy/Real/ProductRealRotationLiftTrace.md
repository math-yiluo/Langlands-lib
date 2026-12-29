# The weighted coset trace of an oriented representative

Fix an oriented class $X$, the chosen representative $\pi_X$ and a unitary lift $U$ of it to the semidirect product with $\mathbb Z^\times$. For a test $f$ with trivial split character and $a\in\mathbb Z^\times$, `orientedTrace` is the trace of the integrated operator

$$
\int_{{}^0G} f(g)\pi_X(g)U(1,a)\,d\mu(g).
$$

The operator is integrated vector by vector. `orientedTrace_spec` gives `HasTwistedTraceOn`. Existence follows by applying `cosetTraceTwist` with the trivial character to the ordinary trace supplied by `oriented_discreteTerm`. The same argument with the pullback of a component character $\nu$ gives the two traces together. Uniqueness of the twisted trace then gives

$$
T_{U\otimes\nu}(a,f)=\nu(a)T_U(a,f).
$$

At the identity component `orientedTrace_one` identifies the answer with the ordinary character integral.

## Opposite components

For the full sign presentation $Y$, let $s=Y(t,a)$ and let $\rho$ extend the kernel label of $X$. Write $\nu_\rho$ for the component character of the corresponding elliptic torus extension. Then `liftTerm` is

$$
\rho(s)T_{U\otimes\nu_\rho}(a^{-1},f).
$$

`liftTerm_packet` verifies the predicate `HasPacketTerm` for this number using the explicit action of `labelledLift`. The opposite components in this formula follow the convention of `HasPacketTerm`. `liftTerm_eq` applies the twist calculation and `opposite_component`. This cancels the two component factors and leaves the alternating pairing at the special component represented by $t$, multiplied by $T_U(a^{-1},f)$.

Under the geometric and stability assumptions of `labelledLift_fibre`, `packetTerm_iff` characterizes every `HasPacketTerm` by this same value. The proof uses the uniqueness of the weighted packet term on the stable fibre. Independence here concerns the extension label in the fixed matching. The reference lift $U$ is still a choice. No identification with a geometric orbital integral is assumed or deduced.
