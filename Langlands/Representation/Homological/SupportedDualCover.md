# Cutting the support of smooth functionals

This is a two-set support construction for `SupportCondition.dual`. It
allows, for example, a cut by the sign of an integer-valued character with
open kernel. The need to work on projectives arises because the indicator
of a half-space need only be invariant under an open subgroup.

Let $G$ be a topological group. Write $D_S$ for the smooth dual subject to
support condition $S$ on each coefficient $c_{\ell,x}(g)=\ell(g^{-1}x)$.
A `Cover S T U` consists of inclusions of $S,T$ into $U$, a subset $E$ of
$G$ invariant on the left and right under an open subgroup $L$, and the
condition that for every $U$-small set $s$, the sets $s\cap E$ and
$s\setminus E$ are respectively $S$-small and $T$-small. The support
conditions $S$ and $T$ can both hold on a given set.

For $W$ equivalent to the intersection of $S$ and $T$, `Cover.sequence`
is the natural complex
$$
D_W \xrightarrow{\ell\mapsto(\ell,\ell)} D_S\oplus D_T
\xrightarrow{(a,b)\mapsto a-b} D_U.
$$
The middle term is implemented as the product of the two underlying
spaces with componentwise action and pullback. It is additive and a map
on it is invertible whenever the two component maps are invertible. The
diagonal is injective. Equality of two forms in $D_U$ identifies them as
a single smooth form satisfying both support conditions, hence one in
$D_W$. This proves exactness in the middle by the faithful exact forgetful
functor to complex modules.

## Surjectivity on projectives

`Cover.shortExact` proves short exactness on projectives of the full
smooth category in carrier universe $\max(u,v)$ for $G$ of universe $u$.
The key step is `Cover.split`. Fix $\ell\in D_U(X)$ and choose an open
subgroup $J$ contained in $L$ and fixing $\ell$. Consider the space of
pairs $(x,f)\in X\times (G\to\mathbb C)$ where $f$ and $c_{\ell,x}-f$
are right $J$-invariant with respective supports small for $S$ and $T$.
It is stable under the diagonal action using [left translation on
functions](../../HarmonicAnalysis/GroupAction.md), given by `GroupAction.leftFunctions`.
Project its smooth vectors to $X$. This map is surjective because each
$x$ lifts using $f=1_E c_{\ell,x}$, a choice fixed on the left by the
intersection of $L$ with an open stabilizer of $x$.

Projectivity gives a linear equivariant section $x\mapsto(x,F(x))$.
Evaluating $F(x)$ at the identity defines $a(x)$. Left equivariance gives
$c_{a,x}=F(x)$, and right invariance implies that $a$ is fixed by $J$.
Thus $a$ lies in $D_S(X)$ and $b=\ell-a$ lies in $D_T(X)$. The pair
$(a,-b)$ maps to $\ell$ under the difference map. No equivariance of the
initial cut under arbitrary left translations is needed.
