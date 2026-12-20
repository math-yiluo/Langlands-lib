# The Jacquet module of an SL₂ principal series along the upper Borel

This module works with the pinned $\mathrm{SL}_2$ model of
`Langlands.Endoscopy.SL2Model`. There $G=\mathrm{SL}_2(F)$, the upper
Borel subgroup is $B$, the character `first` reads the first diagonal entry
$a$ of $b\in B$, and `principalSeries χ s` is the normalized smooth induction
$I(\chi|\cdot|^s)$. Its sections satisfy
$f(bg)=\chi(a)|a|^{s+1}f(g)$ for $b=\operatorname{diag}(a,a^{-1})n$.

## Definitions

* `unipotent F` is the unipotent radical
  $N=\{\begin{psmallmatrix}1&x\\0&1\end{psmallmatrix}\}$, defined as the image in
  $G$ of the kernel of `first`. Since $\det b=1$, an element of $B$ with first
  diagonal entry $1$ also has second diagonal entry $1$.
  `sl2Upper_mem_unipotent` records that every $\begin{psmallmatrix}1&x\\0&1\end{psmallmatrix}$
  lies in it.
* `borel_le_normalizer` proves that $B$ normalizes $N$. The kernel of `first`
  is normal in $B$, so its normalizer in $B$ is all of $B$, and
  `Subgroup.le_normalizer_map` transports this to $G$.
* `borelAction ρ` is the action of $B$ on the unnormalized Jacquet module
  $V_N$ (the $N$-coinvariants `Jacquet.Coinvariants ρ (unipotent F)`)
  given by `Jacquet.action`, before any twist by a modulus character.

## The statement

`BruhatJacquetStatement F` asserts the following for every quasicharacter
$\chi$ of $F^\times$ and every $s\in\mathbb C$, with
$t_a=\operatorname{diag}(a,a^{-1})$, written `upper a 0`.

1. The Jacquet module $I(\chi|\cdot|^s)_N$ is finite-dimensional, of
   dimension $2$.
2. There is a linear functional $\mathrm{ev}$ on it with
   $\mathrm{ev}(\bar f)=f(1)$. On this quotient $t_a$ acts by
   $\chi(a)|a|^{s+1}$.
3. On the kernel of $\mathrm{ev}$, $t_a$ acts by the scalar
   $\chi(a)^{-1}|a|^{1-s}$.

Here $|a|^z$ is `TateRecovery.absPower a z`, defined with the
residue-normalized absolute value. This is the Bruhat-filtration computation
for $G=BwN\sqcup B$. Restriction to the closed cell $B$ gives the
quotient $f\mapsto f(1)$. The sections supported on the open cell
$BwN$ are identified with $C_c^\infty(F)$ through
$f\mapsto f(wn(x))$. Their Jacquet module is the line given by
$\int_F f(wn(x))\,dx$. On that line $t_a$ acts by
$\chi(a)^{-1}|a|^{-(s+1)}\cdot|a|^2$, the last factor coming from
$t_a^{-1}n(x)t_a=n(a^{-2}x)$. Exactness of the Jacquet functor then gives
the two-step filtration of $I(\chi|\cdot|^s)_N$.

After normalizing by $\delta_B^{-1/2}(t_a)=|a|^{-1}$, the two characters are
$\chi|\cdot|^s$ and $\chi^{-1}|\cdot|^{-s}$. This is the case of
$\mathrm{SL}_2$ and its Borel subgroup in the filtration of the Jacquet module
of an induced representation by Bruhat cells in Casselman, *Introduction to
the theory of admissible representations of p-adic reductive groups*
(draft, 1 May 1995), §6.3.
For a quadratic $\chi$ and $s=0$ both terms are the same character
$\chi$. The semisimplified Jacquet module of the whole induced representation
is then $2\cdot\chi$.

This file states the result and does not prove it.
