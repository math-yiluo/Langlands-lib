# Simultaneous cosets and cancellation in Levi vanishing

`Langlands.Stabilization.Geometric.leviCharacter` proves
[`LeviCharacterStatement`](LeviCharacter.md). Write $T=\bigcap_i C_i$.
Although $Z\le D$ and the product character is trivial on $D$, the
individual characters can take nontrivial values on $Z$. The key is to
choose the $z_i\in Z$ independently and then evaluate all the characters
on a single element of $T$.

## Realizing the cosets

Given $z_i\in Z$, the separation hypothesis and `Subgroup.mem_sup` give
$z_i=a_i b_i$ with $a_i\in A_i$ and $b_i\in A_j$ whenever $j\ne i$.
Thus $b_i z_i^{-1}=a_i^{-1}\in A_i$. The lemma `simultaneousCosets`
chooses the $b_i$ and puts $x=\prod_j b_j$. For each $i$,
$$
  xz_i^{-1}=\Big(\prod_{j\ne i} b_j\Big)(b_i z_i^{-1})\in A_i.
$$
The first factor lies in $A_i$ because each $b_j$ with $j\ne i$ does.
Multiplying by $z_i\in Z\le C_i$ gives $x\in C_i$ for every $i$, hence
$x\in T$.

## The descended character

Restrict each $\chi_i$ along $T\hookrightarrow C_i$ and form the product
homomorphism $\rho:T\to\mathbb C^\times$. Global triviality puts
`D.subgroupOf T` in its kernel. Since $D\le T$, `QuotientGroup.lift`
gives a character $\psi$ of $T/D$ with $\psi([y])=\rho(y)$ for every
$y\in T$.

For the representative $x$ above, the kernel hypothesis yields
$\chi_i(x)\chi_i(z_i)^{-1}=\chi_i(xz_i^{-1})=1$. Consequently
$$
  \psi([x])=\prod_i\chi_i(z_i).
$$
This is the identity (9.14). Choose $k$ and $z\in Z$ with
$\chi_k(z)\ne 1$. Prescribing $z_k=z$ and $z_i=1$ for $i\ne k$
gives a class $t=[x]$ with $\psi(t)=\chi_k(z)\ne 1$.

## Cancellation

For any finite enumeration of the quotient, the hypothesis
$f(s)=\psi(s)f(1)$ implies $f(ts)=\psi(t)f(s)$. In
`sum_eq_zero_of_translation`, left multiplication by $t$ reindexes the
sum bijectively. Thus $S=\sum_s f(s)$ satisfies $\psi(t)S=S$.
If $S\ne 0$, cancellation in $\mathbb C$ gives $\psi(t)=1$, a
contradiction. Only this step uses finiteness of the quotient.

The argument follows J. Arthur, *A stable trace formula I. General
expansions* (`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§9, pp. 117–119 and 126–129, especially (9.3), Lemma 9.3 and (9.14).
As explained on the [statement page](LeviCharacter.md), the exceptional
coordinate on p. 127 is $j=i$. Lemma 9.3 supplies nontriviality for the
sum on p. 128. Lemma 9.2 supplies the transfer-factor transformation law
in the application. The proof here assumes the stated subgroup and
character hypotheses and the transformation law for $f$.
