# Changing the $a$-data of an admissible choice

`IsQuasiSplitChoice.deltaIValue_of_aDataChange` assumes that $G$ is
connected reductive and that the initial choice and its update at the
single field `aData` are admissible. Write $R$ for the roots of the
chosen torus in $G$, $R_H$ for the roots transported from $H$, and
$b_\alpha=a'_\alpha/a_\alpha$. For every value $v$ of $\Delta_I$ with
the initial data, the updated data have the value
$$
 v\prod_{O\text{ symmetric in }R\setminus R_H}
         \chi_{\alpha_O}(b_{\alpha_O}).
$$
Here $\alpha_O$ is the representative used by `aDataChangeFactor` and
symmetry means that $O$ is closed under negation. The lemma requires
neither strong regularity nor a global transfer datum hypothesis.

## Proof

The calculation follows Langlands and Shelstad, *On the definition of
transfer factors*, Math. Ann. **278** (1987), Lemma 2.2.C, (2.3.2) and
Lemmas 3.2.C–D. The first choice supplies the Galois action on the root
pairing and the two dual splittings via `deltaIIITwo`. With the root
subpairing and `rootsH`, `mem_endoscopic_roots_iff` then identifies
$R_H$ by the condition $s_T(\alpha^\vee)=1$. The second choice supplies
a witness for its `deltaI` field. These data and `scRootPullback` allow
the application of `ADataChange.value`.

In that calculation the new lift of the $a$-data is used with the
original conjugator. Write $y_\alpha$ for the lifted coroot on
$T_{\mathrm{sc}}$ and use the positive system given by this conjugator.
The Tits representatives cancel in the comparison of (2.3.2), so the
original cocycle is multiplied by
$$
 z_b(\sigma)=\prod_{\alpha>0,\ \sigma^{-1}\alpha<0}y_\alpha(b_\alpha).
$$
An equivariant factorization $b_\alpha=d_\alpha d_{-\alpha}$ makes this
change a coboundary. Such a factorization exists on each pair of
asymmetric orbits by taking $d=b$ on one and $d=1$ on the other. On a
symmetric orbit it exists if $b_\alpha$ is a norm from $F_\alpha$ to
$F_{\pm\alpha}$, by translating a norm witness.

For a symmetric orbit $O$, first compute the class on a torus with
cocharacter lattice the odd integer functions on $O$. The map to
$T_{\mathrm{sc}}$ sends $e_x=\mathbf1_x-\mathbf1_{-x}$ to $y_x$.
Evaluating a trivialization at a positive root gives a norm witness,
so a non-norm gives a nonzero class on this torus. The $e_x$ generate
the lattice and have a common image in the coinvariants, killed by two.
Tate–Nakayama duality must therefore send the nonzero class to the image
of $e_\alpha$. Functoriality gives the pairing $s_T(\alpha^\vee)$.
It is $1$ on $R_H$ and $-1$ on the remaining symmetric orbits, since
there it equals its inverse and differs from $1$. The quadratic
restriction of $\chi_\alpha$ gives exactly the two norm cases outside
$R_H$. Multiplication over the orbits gives the asserted value.

## Scope of the specialization

`deltaIValueADataChange` proves `DeltaIValueADataChangeStatement` from
`ADataChangeValue` by supplying `hdata.reductive` to the lemma above.
The unqualified `IsQuasiSplitTransferData` has correspondence conditions
extending beyond tori. `ToralRelativeStatements` explains the resulting
conflict for $\mu_4$ in characteristic different from two. The proof
uses no such correspondence conditions and gives no existence assertion
for those data. For the formulation with the Weil hypotheses of
`WeilRelativeStatements`, see `Weil.deltaIValueADataChange` in
`WeilDeltaIValueADataChangeProof`.
