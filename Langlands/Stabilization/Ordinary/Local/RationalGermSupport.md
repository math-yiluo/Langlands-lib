# Restriction of the ordinary orbital basis to a rational class

`Langlands.Stabilization.Ordinary.Local.RationalGermSupportStatement`
is a support lemma for the ordinary diagonal term in Arthur, *A stable trace
formula III. Proof of the main theorems*, §3, printed pp. 30–31, 33–34,
around (3.3)–(3.7) (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
It makes explicit the passage from an expansion over the classes above a
stable class $d$ to ordinary Shalika coordinates at a rational class $c$.

Let $A$ be the orbital quotient in `SimultaneousTransfer.Tests` and $p$ the
class map on regular indices. Write $D_y$ for `geometricAt A (classFilter p y)`.
This is the annihilator in the dual of $A.Q$ of the tests whose regular
orbital evaluations vanish near $y$. The map $p$ has an `OrbitalSpace`
presentation over a locally compact, totally disconnected Hausdorff space
$Y$. In particular, tests lift to compactly supported locally constant functions
on a space with a continuous class map to $Y$, and regular evaluations depend
only on the corresponding fibres.

Suppose a subspace $U$ of the dual contains $D_c$ and has a finite basis
$(b_j)_{j\in J}$ with $b_j\in D_{\mathrm{part}(j)}$. Then the coordinates
of any member of $D_c$ in this basis vanish for $\mathrm{part}(j)\ne c$.
The vectors with $\mathrm{part}(j)=c$ give a basis of $D_c$ with precisely
the remaining coordinates. The conclusion includes the possibility $D_c=0$.

For the intended use, $U$ is the ordinary geometric space over $d$ and
$\mathrm{part}$ records rational semisimple classes. A clopen neighbourhood
can separate $c$ from all other labels in the finite expansion, giving the
restriction by cutting off tests. This formulation requires a presentation
for the chosen class map. It neither constructs that presentation for a group
nor imposes rational support on the endoscopic or stable diagonal terms.
