# Support deletion on the right Jacquet block

This is a derived comparison for the ordinary Jacquet calculation before Lemma C.3.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin (arXiv:2410.13504v3). Fix positive ranks $a,b$, a cuspidal datum $\rho$ of rank $b$, the additive character used for derivatives, and the exactness and ring laws used for graded induction. Write $J$ for normalized Jacquet restriction to the standard $(a,b)$ Levi and $\iota_n$ for inclusion into the graded group.

`leviDerivativeK0` is the map induced by the exact partial derivative on this Levi. The derivative–Jacquet comparison (Zelevinsky 1980, Proposition 3.7(b)) identifies the component of order $b$ with this map after $J$ and inclusion in degree $a$. The proof transports the derivative along $(a+b)-b=a$ before comparing its class.

`RightBlockRule` requires a linear map $R$ on the Levi group of classes to send each irreducible external tensor of irreducible admissible $X,Y$ to $[X]$ if the supercuspidal support of $Y$ is exactly $\{\rho\}$, and to zero otherwise. `RightBlockRule.apply` proves
$$
  \delta_\rho(\iota_{a+b}x)=\iota_a R(Jx)
$$
for all virtual classes $x$, where $\delta_\rho$ is `supportDeletion`.

The proof reduces to irreducible input and selects the component of order $b$. On each irreducible subquotient of its Jacquet module, factorization gives an external tensor. If the partial derivative gives $X$, `CutPair.lossPart_eq` identifies the required support change with the singleton condition. In the vanishing case $Y$ cannot have singleton support, since this would force supercuspidality. Finally `agree_on_constituents` sums the two maps over composition factors with multiplicities, using that those factors are subquotients of the given module.
