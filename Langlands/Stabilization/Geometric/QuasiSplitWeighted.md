# Inversion of the supplementary weighted equations

Arthur, *A stable trace formula I. General expansions*, §6, pp. 83–85,
defines the quasi-split endoscopic weighted terms by (6.1)–(6.5).
Inverting (6.4) requires the full extended basis over $F_V$. As explained
on p. 85, the data over $F$ alone need not determine the answer.

## Inversion for distribution-valued rows

For any complex module $U$, `evaluateRows` takes the finite linear
combination of vectors specified by each row. The Kronecker identity for
two row systems implies cancellation on $U$-valued families. Indeed,
the linear combination of the rows themselves is the unit vector at
the specified index. Apply the linear combination map of the given
family to this identity. Only finite supports occur.

`weightedTransfer` uses both adjoint identities of (5.3)–(5.5) from
`transferRows` to give a linear equivalence
$$
   (\Gamma\to U)\simeq(\Delta^{\mathcal E}\to U).
$$
In particular, $U$ can be the space of linear forms on the ambient
test space. Then `supplementary_apply` gives exactly the sum in (6.1)
at each test.

## The quasi-split convention

For quasi-split $G$, (6.3) fixes the transferred value as
$D=\Delta_M I_M$. If $R$ denotes the proper sum in (6.2), the
distinguished residual is $D-R$. `supplementary_unique` proves that
any solution of the sum and transfer equations has this residual and
ordinary-indexed endoscopic family $I_M$. The argument applies for any
proper sum supplied on the extended indices. It does not construct the
smaller stable distributions.

`LeviTerm.withSupplementary` sets the endoscopic field by inverse
transfer of $D$, preserving all other data. The resulting weighted
family is the invariant family. `withSupplementary_eq_iff` characterizes
when an already supplied term agrees with this construction.
`ParabolicTerms.supplementary_par` applies it to every proper Levi and
uses equality of the two coefficient families to identify the parabolic
forms term by term. This calculation needs no rearrangement of sums
and no splitting hypothesis at singular indices.
