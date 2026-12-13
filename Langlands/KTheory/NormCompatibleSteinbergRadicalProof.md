# Nondegeneracy in a tower of finite extensions

The theorem `normCompatibleSteinbergRadical` proves
`NormCompatibleSteinbergRadicalStatement`. It uses Moore's theorem through
`nonarchimedeanMooreSymbol`, and the local Hilbert symbol through
`hilbertNormResidue_localLaws` and `hilbertNormResidueNorm`.

## Detecting the full exponent

Fix a local field $E$ containing a primitive $n$th root of unity. A bimultiplicative
symbol killed by $n$ is constant on pairs of cosets of the open subgroup of $n$th
powers. The proof of `symbol_continuous` uses this observation at each pair of units.
Moore's theorem factors both $s_E$ and the order-$n$ Hilbert symbol through the
same Hilbert symbol with values in the full group of roots of unity of $E$. Call
the two homomorphisms from that finite cyclic group $f$ and $t$.

For a generator $g$, the order $m$ of $f(g)$ divides $n$ and kills all values of
$s_E$. If every divisor of $n$ killing those values is at least $n$, then $m=n$.
Now $f(g^k)=1$ implies $n\mid k$, hence $t(g^k)=1$. Thus every element in the
left radical of $s_E$ is in the left radical of the order-$n$ Hilbert symbol.
Injectivity of its induced pairing on the unit power quotient gives the required
$n$th root. This is `symbol_radical`.

## Norms across a single step

Let $E/K$ have no proper intermediate field. Suppose $m\mid n$ and all
$N_{E/K}(a)^m$ are $n$th powers in $K$. Write $n=md$ and choose a uniformizer
$\pi$ of $K$. The Hilbert pairing of $N_{E/K}(a)$ with $\pi^m$ is trivial for
every $a$. By compatibility with norms the image of $\pi^m$ in $E$ is in the
right radical. Skew symmetry and nondegeneracy give $y^n=\pi^m$ in $E$.
Here `root_in_extension` equips $E$ with the spectral valuation extending that of $K$.

If $y$ belongs to $K$, taking normalized orders gives $n\mid m$. Otherwise $y$
generates $E$ over $K$. The element $y^d/\pi$ is an $m$th root of unity, hence
an $n$th root of unity. It belongs to $K$ since the powers of the chosen primitive
root exhaust these roots in $E$. Thus $y$ satisfies a polynomial $X^d-c$ over
$K$, so $[E:K]\le d$ by `degree_bound`. Taking norms gives

$$ n\,\operatorname{ord}_K(N_{E/K}(y))=m[E:K]\in (0,n]. $$

Consequently $N_{E/K}(y)$ has order one in the valuation, and the assumption
on its $m$th power again gives $n\mid m$. This proves `norm_exponent`.

## Induction

Induct on $[E:F]$ to show that each divisor $m$ of $n$ killing $s_E$ satisfies
$n\le m$. When the bottom and top intermediate fields coincide, use the base
radical hypothesis directly with norm compatibility. Otherwise choose a proper
intermediate field $K$ of smallest relative degree $[E:K]$. Adjoining any element
outside $K$ gives all of $E$, by minimality. By induction and `symbol_radical`,
$s_K$ detects $n$th powers. Since $s_E$ is killed by $m$, norm compatibility puts
every $N_{E/K}(a)^m$ in the radical of $s_K$. The preceding norm argument
finishes the induction, and `symbol_radical` now applies over $E$.
