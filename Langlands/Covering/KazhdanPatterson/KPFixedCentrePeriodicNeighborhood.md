# Small periodic cosets and return by coprime powers

`IsKPCompactModuloCentre g` asks that a single compact set contain representatives of the nonnegative powers of $g$ modulo the centre. This is a sufficient condition for constructing the periodic cosets used by `HasKPCosetPeriod.finite`.

In a totally disconnected locally compact Hausdorff group let $O$ be a neighbourhood of $g$ and $d$ a positive integer. `IsKPCompactModuloCentre.neighborhood` gives a compact open subgroup $K$ with $gK\subseteq O$, an integer $n>1$ divisible by $d$, and a central element $z$ such that
$$g^{-1}Kg\subseteq K,\qquad g^n\in z^d K.$$

First take a compact open subgroup $U$ with $gU\subseteq O$ by van Dantzig's theorem. The compact set of representatives has finite image in the discrete coset space $G/U$. Two powers have representatives with the same image. Taking their quotient in increasing order of exponent gives $g^m=cx$ with $m>0$, $c$ central and $x\in U$. This is `IsKPCompactModuloCentre.recurrence`.

Intersect $g^i U g^{-i}$ for $0\le i<m$. This subgroup $K$ is open by finiteness and compact as a closed subgroup of $U$. It contains $x$ since $x$ commutes with $g$. At the last index conjugation by $g^{-m}$ acts by conjugation by $x^{-1}$, giving the inclusion above. Take $n=2md$ and $z=c^2$.

For a general `HasKPCosetPeriod K g z n` with $z$ central and $n>1$, `HasKPCosetPeriod.return_pow` takes $k$ prime to $n$ and $u\in K$. It gives $l,q\in\mathbb N$ with $kl=1+nq$ and $(g^ku)^l\in z^q gK$. Indeed conjugation allows the subgroup factors to be moved to the right in each product. Now choose $l$ inverse to $k$ modulo $n$ and use $g^n\in zK$. In the neighbourhood construction the multiplier in this last result is $z^d$.
