# Coordinates on a smooth Henselian residue fibre

`Langlands.CommutativeAlgebra.henselianParameters` proves
[`HenselianParametersStatement`](HenselianParameters.md). Let $A$ be smooth
over a Henselian local ring $(R,\mathfrak m)$, let $x:A\to R$ be an
$R$-algebra map and put $I=\ker x$. Suppose the subset $S\subseteq A$
detects integral tangents modulo $\mathfrak m$ as in the statement.
The proof chooses a finite family $f_i\in S$ once and uses it both for
coordinates on the residue fibre and for expansions modulo $I^2$.

This is an internal derivation using Mathlib's local module theory and the
Library's [differential slicing criterion](../AlgebraicGeometry/SmoothAlgebraDifferentialSliceProof.md)
and [Henselian lifting theorem](HenselianSections.md).

## Choosing the functions

Set $q=x^{-1}(\mathfrak m)$ and $T=A_q$. Every denominator maps to a
unit, so $x$ extends to an $R$-algebra map $e:T\to R$. It is surjective
because it fixes scalars, hence local. Write $\mathfrak n$ for the maximal
ideal of $T$. Smoothness gives a finite projective $T$-module
$M=\Omega_{T/R}$ by localization.

`span_of_detect` tests generation of such a module by a family $v_i$.
Suppose every linear form $\lambda:M\to T$ taking the $v_i$ into
$\mathfrak n$ takes all of $M$ into $\mathfrak n$. If the reductions of
$v_i$ fail to span $k\otimes_T M$ for $k=T/\mathfrak n$, a $k$-linear
form vanishes on them and is nonzero on some vector. Compose with the
surjection $M\to k\otimes_T M$ and lift through $T\to k$ by projectivity
of $M$. The resulting $\lambda$ contradicts the test. Thus the reductions
span, and Nakayama's lemma gives generation over $T$.

In `span_local` apply the test to $ds$ for $s\in S$, writing $da$ for
the differential in $T$ of the image of $a\in A$. Given such a form
$\lambda$, the Leibniz rule makes
\[
 a\longmapsto x(a)+\epsilon\,e(\lambda(da))
\]
an integral dual-number tangent. If $\lambda(ds)\in\mathfrak n$ on
$S$, locality sends those values into $\mathfrak m$. Tangent detection
then gives $e(\lambda(da))\in\mathfrak m$ for every $a$. A unit would
map to a unit, so $\lambda(da)\in\mathfrak n$. These $da$ generate $M$
by localization of differentials, proving the test.

`choose_basis` uses `Module.exists_basis_of_span_of_flat` over $T$ to
select a basis $df_i$ among the $ds$. The basis is finite and is reindexed
by `Fin n`. The lemma `exists_notMem_basis_kaehlerDifferential` gives
$g\notin q$ such that the same $df_i$ are a basis of $\Omega_{A_g/R}$.
In particular $x(g)$ is a unit.

## Expansion at the section

Let $B=A/I^2$ with its induced map $p:B\to R$. Its kernel $I/I^2$ has
square zero. Modulo $I$, the element $g$ equals the unit $x(g)$, so it
is a unit in $B$ as well. Thus the quotient map extends to $y:A_g\to B$.
Let $\psi:A_g\to B$ be $p\circ y$ followed by the scalar map $R\to B$.

The difference $\delta=y-\psi$ is an $R$-derivation into $B$ with the
$A_g$-action through $\psi$, since $\delta(u)\delta(v)=0$ for all $u,v$.
In `expansion`, write $da=\sum_i c_i\,df_i$ in the basis on $A_g$ and
apply the linear map induced by $\delta$. Its coefficients act through
$\psi$, giving scalars $\ell_i=p(y(c_i))\in R$. In `first_order`, the
resulting equality in $B$ says exactly
\[
 a-x(a)-\sum_i\ell_i\bigl(f_i-x(f_i)\bigr)\in I^2,
\]
where scalars are viewed in $A$. Taking $a\in I$ gives the claimed
generation of $I/I^2$.

## Bijection on the residue fibre

A section congruent to $x$ has the required residues on the $f_i$.
For surjectivity, let $v_i\equiv x(f_i)\pmod{\mathfrak m}$. In
`realize_tuple` the functions $f_i-v_i$ still have differentials $df_i$.
Since $A_g$ is smooth over $R$, the lemma
`etale_quotient_span_of_basis_kaehlerDifferential` shows that
$A_g/(f_i-v_i)_i$ is étale over $R$. The reduction of the extended
section $x$ kills these equations. `HenselianSections.exists_lift_of_etale`
lifts the resulting residue point to an $R$-point of the quotient.
Restriction to $A$ gives a section congruent to $x$ taking the values
$v_i$ exactly.

For injectivity, `unique_section` takes two sections $y,z$ in the fibre
that agree on all $f_i$. Put $J=y(\ker z)\subseteq R$. The sections are
surjective and $A$ and $R$ are finitely presented over $R$, so $\ker z$
is finitely generated and so is its image ideal $J$. Every difference
$y(a)-z(a)$ belongs to $J$ by subtracting the scalar $z(a)$ from $a$.
For $u,v\in I$ the identity
\[
 y(uv)-z(uv)=y(u)\bigl(y(v)-z(v)\bigr)+z(v)\bigl(y(u)-z(u)\bigr)
\]
puts the difference in $\mathfrak m J$. By additivity this holds on
$I^2$. In the expansion of any $a$, the two sections agree on the scalar
and linear terms, so every difference belongs to $\mathfrak m J$.
Taking $a\in\ker z$ gives $J\subseteq\mathfrak m J$. Nakayama's lemma
forces $J=0$ and hence $y=z$. The argument requires neither Noetherianity
nor completeness of $R$.
