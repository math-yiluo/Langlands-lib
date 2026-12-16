# The common saturation and its annihilator

`Langlands.Endoscopy.Nonstandard.annihilatorSaturation` proves
[`AnnihilatorSaturationStatement`](AnnihilatorIndex.md). For commensurable
subgroups $S_1,S_2$ of a finite free abelian group $X$, the common saturation
$T$ gives a canonical choice of denominator in the character index formula.
Write $K(S)$ for the complex characters of $X$ trivial on $S$, $K_i=K(S_i)$
and $D=K(T)$. Then $D$ has finite index in each $K_i$, with

$$
 [K_i:D]=[T:S_i].
$$

## Finding the common saturation

An element $x$ belongs to `latticeSaturation S` if $nx\in S$ for some
positive integer $n$. In particular, taking $n=1$ gives `le_latticeSaturation`.
For subgroups $A,B$ with `A.IsFiniteRelIndex B`, put
$d=[B:A\cap B]$, written `A.relIndex B`. This number is positive and
annihilates $B/(A\cap B)$. Thus if $nx\in B$ with $n>0$, then
`AddSubgroup.nsmul_relIndex_mem` gives

$$
 (dn)x=d(nx)\in A.
$$

This proves `latticeSaturation_le_of_isFiniteRelIndex`. Applying it in both
directions gives $T=\operatorname{sat}(S_1)=\operatorname{sat}(S_2)$.

For $T=\operatorname{sat}(S)$, `isFiniteRelIndex_latticeSaturation` proves
finiteness of $T/S$ directly. The inclusion $T\hookrightarrow X$ is injective
and $X$ is finitely generated over the Noetherian ring $\mathbb Z$. Hence
`Module.Finite.of_injective` gives finite generation of $T$, which passes to
its quotient by `S.addSubgroupOf T`. For each class choose a representative
$x\in T$. The positive integer witnessing $x\in\operatorname{sat}(S)$ kills
the class because $nx\in S$. Now `AddCommGroup.finite_of_fg_isAddTorsion`
gives finiteness. This step needs only finite generation of $X$.

## Passing to characters

Apply [`annihilatorQuotient`](AnnihilatorQuotient.md) to each inclusion
$S_i\le T$. It gives $D\le K_i$ of finite index and the two equalities

$$
 [K_i:D]=\#\operatorname{Hom}(T/S_i,\mathbb C^\times)=[T:S_i].
$$

With $i_j=[K_j:D]$, these inclusions and finiteness statements allow
[`annihilatorIndex`](AnnihilatorIndexProof.md) to be applied to $D$. It gives

$$
 i_2^{-1}i_1=\frac{i_1}{i_2}=[S_2:S_1]=[S_1:S_2]^{-1},
$$

where $[S_2:S_1]$ is `relativeIndex S₂ S₁`. The first factor in
Waldspurger's §6.3, p. 170, (20) is the inverse of the index for $K_2$.
The last equality agrees with the correction to p. 171 in *Errata*,
3 November 2009, §1, p. 1. The [statement page](AnnihilatorIndex.md)
gives the source references and the dictionary for (20). The proof here
uses only the lattices and their characters and requires no geometric
identification of $D$.
