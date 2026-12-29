# Expressing the change of Weil index on a common torus

Assume `WeilRootChangeStatement`. Work over a nonarchimedean local field of characteristic zero with an algebraic closure. Write $\tau$ for a linear equivalence satisfying $\psi'(B_{P'}(v,w))=\psi(B_P(v,\tau w))$. For a regular chart $X$ of a connected reductive group at $x$, prescribe a coordinate of $\tau x$ on the same torus. `chart_change` identifies this coordinate with the one given by the Weil root formula by injectivity of the chart Lie map. Thus that formula supplies a-data $a,a'$ with exactly the required old and new differentials. Writing $r_P(x)$ for `cartanIndex P x`, it yields $\lVert r_P(x)\rVert=1$ and

\[
 \gamma_{P'}r_P(x)=\gamma_P r_{P'}(x)
    \operatorname{NormSigns.product}(\rho_X,R_X,a'/a).
\]

`chart_change_on_target` moves the formula to a regular chart $Z$ at $z$. Let $f$ identify the chart tori and carry the old and new coordinates to those prescribed on $Z$. Assume $L$ is a Galois-stable finite set of characters there, with $\alpha\in L$ exactly when $f^*\alpha\in R_X$. Given compatible target data $R,R'$ at the original points, and unit families $A,A'$ with the prescribed differentials on $L$, the identity becomes

\[
 \gamma_{P'}r_R(z)=\gamma_P r_{R'}(z)
    \operatorname{NormSigns.product}(\rho_Z,L,A'/A).
\]

Indeed `cartanIndex_eq` transfers each Cartan factor. Pullback intertwines Galois actions, and `chartValue_pullback` identifies both unit families on the indicated roots. Equivariance of the ratio follows from the two a-data on $X$. Thus `NormSigns.product_congr` identifies the products, independently of the values of $A,A'$ outside $L$.
