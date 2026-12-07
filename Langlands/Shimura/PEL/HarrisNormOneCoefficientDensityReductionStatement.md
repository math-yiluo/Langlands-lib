# Orbital density of a discrete-series coefficient from its vanishing form

This module states `HarrisNormOneCoefficientDensityReductionStatement`, the
implication
$$\texttt{HarrisNormOneCoefficientOrbitalVanishingStatement}\ \Longrightarrow\
\texttt{HarrisNormOneCoefficientDensityStatement}$$
for the Harris norm-one group $G_1=\{|\nu|=1\}$, with the same universe
parameters `u v w h` on both sides. It does not prove the implication.

## The two sides

Let $I$ be `Option {f : TestFunction σ χ // IsCentrallyCovariant D f}`: the
index `none` stands for the normalized inverse coefficient
$b(g)=d\,\langle x,P_0(g^{-1})x\rangle$ of a discrete series $P_0$, and
`some f` for the restriction of a centrally covariant compact test $f$ to
$G_1$.

- `HarrisNormOneCoefficientDensityStatement` (through
  `HarrisNormOneCoefficientOrbitalDensity`) says that at every regular
  semisimple $\gamma$, for all centralizer and quotient measures, the vector
  of regular orbital integrals $(O_\gamma(h_i))_{i\in I}$ lies in the closure,
  in $\mathbb C^I$ with the product topology, of the span of the vectors
  $\bigl(\int_{G_1}h_i\,\Theta\,d\mu\bigr)_{i\in I}$, where $\Theta$ runs over
  the regular character functions of tempered representations with central
  character $\chi^{-1}$.
- `HarrisNormOneCoefficientOrbitalVanishingStatement` says that every
  finitely supported coefficient vector, written as $t$ at `none` and $a_f$ at
  `some f`, that annihilates all these character vectors also annihilates the
  orbital vector.

## Why the implication holds

A neighbourhood of a vector $v\in\mathbb C^I$ in the product topology contains
a set of vectors that are close to $v$ on a finite set $J$ of indices. It is
enough to find, for every finite $J$, an element $w$ of the span with
$w_j=v_j$ for $j\in J$. Project to $\mathbb C^J$: if the projection of $v$
were not in the projection of the span, a linear form on $\mathbb C^J$ would
vanish on the projected span and not at $v$. Its coefficients form a
finitely supported vector on $I$ that annihilates every character vector but
not $v$, contrary to the vanishing statement. Splitting the coefficient
vector into its value $t$ at `none` and its values $a_f$ at `some f` turns
the annihilation conditions into the hypothesis and conclusion of
`HarrisNormOneCoefficientOrbitalVanishingStatement`.

The argument is only linear algebra and topology on $\mathbb C^I$; it uses no
property of the orbital integrals or of the characters and no convergence of
integrals, because both statements keep every integral separate.
