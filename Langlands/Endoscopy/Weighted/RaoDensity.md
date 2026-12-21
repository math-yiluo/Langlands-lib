# Square root density on the unipotent parameter space

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, recalls Ranga Rao's measure formula. Its Lie algebra
variable lies in an open set and has density given by the square root
of the absolute value of a polynomial. `RaoDensityStatement` gives
measure lemmas for using this factor in the shift of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. The two assertions here are derived
statements. The orbital integral formula and the verification of the
dilation condition for a particular orbit are separate mathematical
questions. This file does not give Lean proofs.

Let $F$ be a nonarchimedean local field. On $X=F^\iota$ with $\iota$
finite let $dx$ be additive Haar measure. For an open set $O$ and a
polynomial $P$ nonzero somewhere on $O$, put
$$ d(x)=1_O(x)\sqrt{|P(x)|_F},\qquad \nu=d\,dx, $$
where `raoDensity` uses the residue normalized absolute value and
returns an extended nonnegative real. A constant in the measure
formula can be included in $dx$.

## Total mass

`RaoDilationStatement` concerns the case of positive dimension.
Suppose $aO\subseteq O$ for some $a\in F$ of norm greater than one.
Then $\nu(X)=\infty$. The condition is motivated by the dilation of a
nilpotent element by the diagonal torus in the $\mathfrak{sl}_2$
construction. It is only an assumption on the open set.

For the argument take $x\in O$ with $P(x)\ne0$. The one-variable
polynomial $P(tx)$ is nonzero, so $|P(a^n x)|_F$ is eventually bounded
below by a positive constant, by dominance of the leading term.
The open set of such $x$ has positive Haar measure. By a countable
union over rational positive lower bounds and starting indices one
gets a measurable subset of positive measure with a common bound and
starting index. Its dilates stay in $O$, and their Haar volumes grow
by the factors $|a|_F^{n\cdot\#\iota}$. The density lower bound on
these dilates gives the assertion. Homogeneity of $P$ is unnecessary.

## Auxiliary Haar measure

`RaoSectionDataStatement` also fixes additive Haar measure $\tau$ on
$F^\kappa$ for finite $\kappa$. In positive dimension assume the same
dilation hypothesis and $\kappa$ nonempty. In dimension zero take
$\kappa$ empty and normalize $\tau$ to have total mass the value of
$d$ at the unique point. Then $\nu$ and $dx\otimes\tau$ have the same
total mass. The density is measurable with countable range, $\nu$ is
sigma-finite and $\nu$-almost all points lie in $O$.

For every compact $T\subset X$, restricting $\nu$ to $T$ gives the
measure of density $d$ relative to $dx$ restricted to $T$. There is a
compact $K\subset F^\kappa$ with $d(x)\le\tau(K)$ on $T$, such that
either all singleton masses of $\tau$ are zero or $d(x)=\tau(K)$ on
$T$. These are the local volume conditions of `DensitySectionStatement`.
Indeed, the nonzero absolute values are integer powers of the residue
cardinality. The continuous square root factor is bounded on $T$.
In positive dimension compact balls exhaust the auxiliary space of
infinite measure, and additive Haar measure is diffuse. In dimension
zero take the entire auxiliary space.
