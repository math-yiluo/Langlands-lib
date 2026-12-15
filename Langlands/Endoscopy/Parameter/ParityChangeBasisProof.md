# Change of basis for conjugate self-duality and parity

`parityChangeBasis` proves [ParityChangeBasisStatement](ParityComparisonStatement.md).
For any group $\Gamma$, conjugation data $(c,d)$, representation
$\rho:\Gamma\to\mathrm{GL}_N(\mathbb C)$ and invertible matrix $P$, put
$\rho^P(g)=P\rho(g)P^{-1}$. Then $\rho^P$ and $\rho$ have the same
conjugate self-duality condition, the same set of parities and equal
determinant characters.

## Pulling back the two witnesses

The proof works directly with the [matrix and bilinear form definitions](ConjugateDuality.md).
The helper `pullbackDualityAndParity` takes an invertible $Q$ satisfying
$Q\sigma(g)=\rho(g)Q$ for every $g$ and transfers witnesses from $\rho$ to $\sigma$.

For unsigned duality, let $A$ intertwine $\rho$ with the dual of $\rho\circ c$.
Then $Q^t A Q$ is invertible since $\det(Q^t)=\det Q\ne 0$. Evaluating
the relation for $Q$ at $c(g)^{-1}$ and transposing gives the last equality in
$$
\begin{aligned}
(Q^t A Q)\sigma(g)
  &= Q^t A\rho(g)Q \\
  &= Q^t (\rho(c(g))^{-1})^t A Q \\
  &= (\sigma(c(g))^{-1})^t (Q^t A Q).
\end{aligned}
$$

For parity $\varepsilon$, keep the sign condition and pull back the form to
$B_Q(x,y)=B(Qx,Qy)$. Lean uses `LinearMap.BilinForm.congr` with the inverse
of the linear equivalence defined by $Q$, which gives this formula and
preserves nondegeneracy. The relation for $Q$ in both arguments gives
$$
B_Q(\sigma(c(g))x,\sigma(g)y)
= B(\rho(c(g))Qx,\rho(g)Qy)=B_Q(x,y).
$$
Using the relation at $d$ gives the required symmetry
$$
B_Q(x,y)=\varepsilon B(Qy,\rho(d)Qx)
        =\varepsilon B_Q(y,\sigma(d)x).
$$

## Applying the pullback

With $Q=P$ the pullback takes witnesses for $\rho^P$ to witnesses for $\rho$.
With $Q=P^{-1}$ it takes witnesses for $\rho$ to witnesses for $\rho^P$.
This proves both equivalences, the second one for each $\varepsilon\in\mathbb C$.
Finally the determinant maps into the commutative group $\mathbb C^\times$,
so $\det(\rho^P(g))=\det(P)\det(\rho(g))\det(P)^{-1}=\det(\rho(g))$.
Extensionality gives equality of the two characters.
