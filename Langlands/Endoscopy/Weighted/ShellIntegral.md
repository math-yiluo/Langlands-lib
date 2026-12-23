# A constant weight on the nonintegral radical shell

For a toral cell in an integral model, let $L$ and $U$ be the Levi and radical of the model cocharacter. Write $K$ for the integral subgroup and $X$ for the ambient image of $x\in\mathfrak l(F)$. Suppose the ratio $r=D_L(x)/D_G(X)$ of the normalized Lie discriminant factors is at least one.

The condition `RationalLie.ToralCell.ShellWeight` on a real weight $w$ requires that whenever $g=mtk$ with $m\in L(F)$, $t\in U(F)$, $k\in K$ and $\operatorname{Ad}(g^{-1})X$ integral, the weight be zero for $t\in K$ and a fixed number $d$ for $t\notin K$. Only the support of the lattice test matters here.

Let $J$ denote the unit test along the orbit and $\nu$ the ambient quotient measure of a `CellRow.Comparison` at this toral cell. For $d\ge 0$ and a nonnegative measurable weight on the quotient whose pullback satisfies this condition, `CellRow.Comparison.integral_shell` gives the complex integral identity
$$
\int w J\,d\nu = d(1-r^{-1})\int J\,d\nu.
$$

To prove it, fix $m$. The rightmost compact integration is a probability average and the lattice is invariant under $K$. If the image of $\operatorname{Ad}(m^{-1})x$ is outside the ambient lattice, both integrands vanish by the lattice splitting in `ToralCell.shift_volume`. Otherwise $J$ is the indicator of the set of integral shifts in $U(F)$, of volume $r$. The weighted integrand is $d$ times the indicator of the difference of this set and $U(F)\cap K$, which has volume $r-1$ by `ToralCell.shell_volume`. Measurability follows from continuity of the shift and openness of the lattice and the integral subgroup. This proves `ToralCell.fibre_shell` via $d(r-1)=d(1-r^{-1})r$.

Apply `LeviIwasawaProof.leviIwasawa` to both nonnegative integrands, with the compatible stabilizer measures from the comparison and radical measure normalized on the integral subgroup. Pull the common factor through the remaining integral and convert the extended nonnegative integrals to complex integrals using the real indicator. This argument avoids division by an orbital integral and also applies when the unweighted integral is zero.
