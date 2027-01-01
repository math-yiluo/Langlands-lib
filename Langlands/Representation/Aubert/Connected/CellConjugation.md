# Conjugation of open-cell maps

Let $D,J$ be two `Langlands.Aubert.General.CellChart` structures in $G$ with
coordinate groups $Z,Z'$. Write $T$ for pullback along a multiplicative
homeomorphism $e:Z'\to Z$, and $i,r,\eta$ for the induction, Jacquet and
open-cell maps. For $n\in G$ assume $n^{-1}P_D n\subseteq P_J$. The
isomorphisms $\alpha:i_D\to i_J T$ and $\beta:r_J\to T r_D$ are given.
`IsConjInd` requires $\alpha(f)(g)=f(ng)$ and `IsConjRes` requires
$\beta_X([x])=[X(n)x]$. A `ConjLevel` consists of the compatibility
conditions for compact open subgroups $L,H$ which are opposite cell levels for
$D,J$ respectively and satisfy $n H n^{-1}=L$.

Denote the volumes of intersection with the respective Jacquet radicals by
$v_D(L)$ and $v_J(H)$. For a vector admitting a direct section at $L$,
`conj_unit_apply` gives the following equality on that vector.

$$
 T(r_D(\alpha_A)\circ \eta_{D,A}) =
 \frac{v_J(H)}{v_D(L)}\, \beta_{i_J T A}\circ \eta_{J,T A}.
$$

`conj_unit` gives the morphism equality for all smooth $A$ when the volume
ratio has a fixed value on pairs cofinal in $L$.

The proof is internal to the open-cell calculation of `Connected.CellChart`.
For a section $f$ representing $t$ at level $L$, take the translate of
$\alpha(f)$ by $n^{-1}$ under the right translation action. Its value at
$g$ is $f(ngn^{-1})$, hence it equals $t$ on $H$ and vanishes off $P_J H$.
This proves `conj_section`. On the Jacquet class of this translate, the
factor $X(n)$ in $\beta_X$ cancels the translation, leaving the class of
$\alpha(f)$. Applying `unit_apply` twice leaves the indicated ratio. For
morphisms, use `exists_isSection` and the cofinality hypothesis separately
for each vector.
