# The elliptic star sign as an unramified character value

`KPTameEllipticCharacterSign` states that `KPTameEllipticCharacterUnit` implies `KPTameEllipticUnit` over a characteristic-zero nonarchimedean local field $F$ containing a primitive $n$th root of unity, for $n>0$ prime to the residue characteristic. The theorem `kpTameEllipticUnit_of_character` proves this implication.

Both comparisons concern positive rank, an integral topological Jordan decomposition $g=su$ with $g$ regular elliptic, $g^n$ and $u$ regular semisimple, and $s^n=xI$ for a valuation unit $x$ having no $n$th root in $F$. Put $E=F(\sqrt[n]{x})$ and take an unramified character $\chi$ with kernel the norm subgroup of $E/F$. Write $e$ for its kernel index and $R$ for `kpRootSumDiscriminant g.val`. In the character version the coefficient of the integral weighted by $\chi\circ\det$ is the Weyl factor of $u$ times
\[
  \begin{cases}\chi(R)& e\text{ even},\\1& e\text{ odd}.\end{cases}
\]
The comparison quantifies over a proof that $R\ne 0$ when $e$ is even. The other coefficient remains the Weyl factor of $g$.

## Proof

The formula follows from the elliptic Hilbert symbol expression for the star sign. Polynomial evaluation identifies the field $K=F[T]/(\operatorname{charpoly}_g)$ with the matrix centralizer of $g$. In particular $s$ comes from a root of $T^n-x$ in $K$. Splitting this polynomial embeds $E$ into $K$ with a root $t$ mapping to that element. The local norm index theorem gives $e=[E:F]$, and `generator_binomial` gives $e\mid n$ and $t^e\in F$.

For odd $n$ both coefficients use sign one. For even $n$, two is a valuation unit. If $e$ is odd, $s^e$ is a scalar unit, so `kpJordanOddScalarSign` applies. For even $e$, regularity of $g^n$ ensures $R\ne 0$ by `kpStarFactorNorms_of_regular_pow`. By `jordan_square` and polynomial evaluation, the class $A$ of $T$ in $K$ is $tv^2$ for some $v\in K$.

The formulas `EllipticStar.sign_eval` and `root_norms` express the sign as $(A,Y)_K(-1,R)_F$ with $N_{K/F}Y=R^2$. The quadratic Hilbert symbol ignores $v^2$, and norm compatibility gives $(A,Y)_K=(t,N_{K/E}Y)_E$. Transitivity of norms shows $\chi(R^2)=1$. The nonsquare criterion `kummerGeneratorNorm` supplies the remaining norm condition in `normCharacterSign`, which evaluates the product as $\chi(R)$. Substitution in the relative unit comparison proves the implication.
