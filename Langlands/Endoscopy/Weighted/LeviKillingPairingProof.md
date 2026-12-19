# Proof that the Killing form pairs opposite unipotent Lie algebras

`leviKillingPairing` proves `LeviKillingPairingStatement`.

## The abstract lemma

`LeviKillingPairing.eq_zero_of_killing_orthogonal` works in a
finite-dimensional Lie algebra $L$ over a field $K$ of characteristic zero
whose radical is its centre (`LieAlgebra.HasCentralRadical`). It takes an
element $H\in L$ and submodules $E_n$ ($n\in\mathbb Z$) with
$x\in E_n\iff[H,x]=nx$ and $\sum_n E_n=L$. If $a\in\sum_{n\ge1}E_n$ and
$\kappa(a,b)=0$ for every $b\in\sum_{n\ge1}E_{-n}$, then $a=0$.

The proof runs as follows.

1. Invariance of the Killing form, `LieModule.traceForm_apply_lie_apply'`,
   gives $(n+m)\,\kappa(x,y)=0$ for $x\in E_n$, $y\in E_m$. Hence
   $\kappa(E_n,E_m)=0$ whenever $n+m\ne0$, because $K$ has characteristic
   zero.
2. So $\kappa(a,y)=0$ for every $y\in E_m$. If $m<0$, the hypothesis gives
   this. If $m\ge0$, the first step does, since $a$ lies in the sum of the
   $E_n$ with $n\ge1$. The $E_m$ span $L$, so `Submodule.iSup_induction`
   gives $\kappa(a,L)=0$.
3. Thus $a$ lies in the Killing orthogonal of $L$, which lies in the radical
   (`LieAlgebra.killingCompl_top_le_radical`). The radical is the centre, so
   $[H,a]=0$ and $a\in E_0$.
4. The $E_n$ are the eigenspaces of $\operatorname{ad}H$ at the distinct
   scalars $n$, so they are independent
   (`Module.End.eigenspaces_iSupIndep`). In particular $E_0$ is disjoint
   from $\sum_{n>0}E_n$ (`iSupIndep.disjoint_biSup`). Since $a$ lies in
   both, $a=0$.

## Opposite cocharacters

`LeviKillingPairing.cocharacterLieVector_opposite` shows that the tangent
vector $d\nu^{-1}(1)$ of the opposite cocharacter is $-d\nu(1)$. The opposite
cocharacter is the composite of $\nu$ with the power map $t\mapsto t^{-1}$
of $\mathbb G_m$. On the tangent point $1+\varepsilon$ the power map gives
$(1+\varepsilon)^{-1}$ (`GroupScheme.Dynamic.comp_powerHom`). The
differential of $\nu$ is a group homomorphism on identity kernels, so it
carries this inverse to the inverse of $d\nu(1)$, that is, to $-d\nu(1)$ in
the additive Lie algebra.

`LeviKillingPairing.weightSpace_opposite` assumes characteristic zero and a
group locally of finite type. It identifies the $m$-weight space of
$\nu^{-1}$ with the $(-m)$-weight space of $\nu$. By
`GroupScheme.Lie.mem_weightSpace_powerHom_iff`, both are eigenspaces of the
bracket with a tangent vector: $d\nu^{-1}(1)$ for the first and $d\nu(1)$ for
the second. The previous lemma turns one condition into the other.

## The unipotent Lie algebras

`LeviKillingPairing.range_unipotentHom` identifies the image of
$\operatorname{Lie}U_G(\chi)$ in $\mathfrak g$ with
$\sum_{n\ge1}\mathfrak g_n(\chi)$, the sum of the weight spaces of the power
characters $n\ge1$. The image is the tangent submodule of the subgroup
functor $U_G(\chi)$, because the chosen subgroup represents it
(`GroupScheme.SubgroupFunctor.lie_eq_range` with
`GroupScheme.Dynamic.Affine.isRepresentedBy_unipotentHom`). The third part
of `GroupScheme.dynamicLie` computes that tangent submodule.

## The main proof

A connected reductive $G$ is smooth. In characteristic zero its Lie algebra
has central radical (`GroupScheme.Lie.hasCentralRadical_of_isConnectedReductive`)
and is finite-dimensional (`GroupScheme.Lie.finiteDimensional_lieKernel`).
The weight spaces of any cocharacter $\chi$ give the family $E_n$ of the
abstract lemma, with $H=d\chi(1)$. They are eigenspaces by
`mem_weightSpace_powerHom_iff` and they span $\mathfrak g$ by
`GroupScheme.Lie.iSup_weightSpace_powerHom_eq_top`.

Write $\mu=\nu^{-1}$. For the first conjunct, apply the lemma with
$\chi=\nu$. By `range_unipotentHom`, $\mathfrak u$ is
$\sum_{n\ge1}\mathfrak g_n(\nu)$. By `weightSpace_opposite`,
$\sum_{n\ge1}\mathfrak g_{-n}(\nu)=\sum_{n\ge1}\mathfrak g_n(\mu)$, which is
$\bar{\mathfrak u}$.

For the second conjunct, apply the lemma with $\chi=\mu$. The same lemmas
identify $\sum_{n\ge1}\mathfrak g_{-n}(\mu)$ with $\mathfrak u$, and the
Killing form is symmetric (`LieModule.traceForm_comm`).

The main theorem raises `maxHeartbeats` to 2,000,000. With the default
limit, the definitional unification check made when the abstract lemma is
applied to the weight spaces (whose module structure must be matched with
the one coming from the Lie algebra structure of `RationalLie.Space G`)
exceeds the limit.
