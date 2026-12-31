# Duality on standard summands and GL blocks

Arthur, *The Endoscopic Classification of Representations*, §1.4, p. 27,
writes $\psi=\bigoplus_k\ell_k(\mu_k\boxtimes\nu_k)$ in (1.4.1).
The preceding display gives the unramified shifts for each summand.
In §3.3, p. 139, the triplet condition following (3.3.1) is
$\widehat\theta_v(c_v)=c_v c(\omega_v)$ almost everywhere. It selects the
families used for the twisted group in (3.3.11), p. 144,
$I_{\rm disc,\psi}(\widetilde f)=I_{\rm disc,t(\psi),c(\psi)}(\widetilde f)$.
`HeckeDualBlocksStatement` is a derived local criterion for the duality step
in the identification of $c(\psi)$.

## The chart hypothesis

For almost every good finite place $v$ of $F$, `Chart` makes the following
assumptions on the data of `HeckeParameter` over $E/F$. For $w$ over $v$,
let $S_w(x)$ be the standard submatrix of $x^{f(w/v)}$, where $f(w/v)$ is
the residue degree. Put $M_w(a)$ equal to the matrix of geometric Frobenius
on an individual cuspidal label $a$. Write $B\sim A^{-t}$ when $A$ is
invertible and $B$ is conjugate to its inverse transpose.

* A permutation $\sigma$ of the places above $v$ preserves the residue
  cardinalities. Each dual group element acts on each standard summand by
  an invertible change of basis.
* For every Frobenius lift $x$ there is a lift $y$ with
  $\widehat\theta_v(x)=c(\omega_v)y$ and
  $S_w(y)\sim S_{\sigma w}(x)^{-t}$ for all $w$.
* If $a$ is unramified at $\sigma w$, its dual is unramified at $w$ and
  $M_w(a^\vee)\sim M_{\sigma w}(a)^{-t}$.

These are inputs on the actual standard coordinates and individual unshifted
labels. The permutation allows the exchange of places in conjugate duality.
The criterion does not construct charts or require that $E/F$ be quadratic.

## From a single label to arbitrary multiplicities

For geometric Frobenius of norm $q_w^{-1}$, a length $d$ block contributes
$\prod_e\det(TI-q_w^{-e}M_w(a))$ with $e=(d-1)/2-j$, $0\le j<d$.
This lists the powers on p. 27 in reverse order. The characteristic
polynomial of an inverse transpose is $P^*(T)=P(0)^{-1}T^{\deg P}P(1/T)$
for $P$ the characteristic polynomial of the original invertible matrix.
`reciprocal` multiplies over products. Inversion changes a scalar factor
$q_w^{-e}$ to $q_w^e$, and `negative` proves that negating the exponents
reverses their list. Hence `Chart.one` gives a reciprocal polynomial for
one dual block. `Chart.sum` multiplies this identity over the entire
multiset, keeping all multiplicities.

Conjugate lifts have conjugate return matrices by restriction of the
intertwining equation to the standard columns (`Chart.invariant`). Thus if
a family fits $s$, almost everywhere outside its level the corrected lift
$y$ has the polynomials of the dual sum at every $w$, for **every**
representative of its orbit. This is `HeckeFrobeniusBlocks.TwistFormula`.
For a family satisfying the triplet condition, centrality of $c(\omega_v)$
relative to the dual group identifies this orbit with the original one.
`TwistFormula.duality` then gives `HeckeParameter.Duality`, meaning that the
same family fits the dual sum. Identifying the two sums would also require
a rigidity argument.
