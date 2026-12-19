# Paired extensions on a finite product, determined factor by factor

`Langlands.Endoscopy.Tempered.blockExtension` proves
[`BlockExtensionStatement`](BlockExtensionStatement.md) for all four universe
levels: `b` for the index type of the factors, `m` for the groups, `j` for the
index type of the classes and `v` for the representation spaces. The reduction
is the theorem `blockExtension_of_extensionDetermination`. It takes
[`ExtensionDeterminationStatement`](ExtensionDeterminationStatement.md) at the
levels `max b m`, `max b v` and `j` as a hypothesis, the levels of the product
group $\prod_i H_i$ and of the tensor products $\bigotimes_i V_{ai}$.
`blockExtension` supplies this hypothesis by
`Langlands.Endoscopy.Tempered.extensionDetermination`. The argument is the
spectral half of the product calculation for Lemma 6.3.1 of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, pp. 106–107, as explained on the statement page.

## The comparison extension

Let $\eta(g)_i=\theta_i(g_i)$, let $B_i$ be extensions of $\pi_i$ for
$\theta_i$ and let $p$ be a unit of $\mathbb C$. The definition
`tensorExtension θ η hη π B p` is the linear automorphism $p\bigotimes_i B_i$
of $\bigotimes_i V_i$. It is `PiTensorProduct.congr` of the factor
equivalences followed by multiplication by $p$ (`LinearEquiv.smulOfUnit`). It
is an extension of the external tensor product $\boxtimes_i\pi_i$
(`FiniteTensor.external`) for $\eta$. On a pure tensor the intertwining
relations of the factors give

$$
p\bigotimes_i B_i\bigl(\pi_i(g_i)x_i\bigr)
=p\bigotimes_i\pi_i(\theta_i(g_i))B_ix_i
=\Bigl(\boxtimes_i\pi_i\Bigr)(\eta g)\Bigl(p\bigotimes_i B_ix_i\Bigr),
$$

and `PiTensorProduct.ext` extends the identity from pure tensors. The theorem
`tensorExtension_toLinearMap` states that the underlying linear map is $p$
times `PiTensorProduct.map` of the $B_i$.

## Equality of the weighted characters on product tests

Write $\Theta_{ai}(f)=\operatorname{tr}(\pi_{ai}(f)B_{ai})$ for the twisted
distribution on $H_i$ with respect to $\mu_i$. Write $C_a$ for
`tensorExtension` of the family $(B_{ai})_i$ and the unit $p_a$. Let
$f=\bigotimes_i f_i$ be a product test (`SchwartzBruhat.piTensor`). The
availability hypothesis gives values $t_i$ with `Match i (f i) (t i)` for all
$i$. By the defining identity, the weighted character of the $A_a$ takes the
value $\prod_i t_i$ at $f$.

For the $C_a$, `BaseChange.twistedDistribution_smul` and
`BaseChange.twistedDistribution_external_piTensor` give

$$
\operatorname{tr}\Bigl(\Bigl(\boxtimes_i\pi_{ai}\Bigr)(f)\,C_a\Bigr)
=p_a\prod_i\Theta_{ai}(f_i)
$$

for the product measure. For $i\ne r$ the separate factor identity gives
$\Theta_{ai}(f_i)=t_i$ for every class $a$. Splitting off the slot $r$
(`Finset.mul_prod_erase`) and applying the residual identity to $t_r$, the
weighted character of the $C_a$ at $f$ is

$$
\sum_a c_a\,p_a\,\Theta_{ar}(f_r)\prod_{i\ne r}t_i
=t_r\prod_{i\ne r}t_i=\prod_i t_i .
$$

Hence the two weighted characters (`extensionCharacter`) agree on every
product test.

## Determination of the extension

Product tests span the Schwartz–Bruhat space of the product
(`HarmonicAnalysis.SchwartzBruhat.span_piTensor`). Each
$\boxtimes_i\pi_{ai}$ is admissible (`FiniteTensor.isAdmissible_external`). It
is irreducible by `FiniteTensor.isIrreducible_external`, which applies
because every endomorphism of an irreducible admissible factor is scalar
(`admissibleSchur_scalarEndomorphism`). The external products are pairwise
inequivalent by hypothesis. The automorphism $\eta$ is continuous and has a
positive iterate equal to the identity. `ExtensionDeterminationStatement` for
the product group with the product measure therefore gives $A_a=C_a$ whenever
$c_a\ne0$. Hence $A_a=p_a\bigotimes_iB_{ai}$ as linear maps. At a class of
weight zero the theorem asserts nothing.

## The decomposable functional

Let $\Omega$ be a functional on $\bigotimes_iV_{ai}$ with
$\Omega(\otimes_ix_i)=\prod_i\omega_i(x_i)$, where $\omega_i\circ B_{ai}=\omega_i$
for each $i$. Then $\Omega\circ\bigotimes_iB_{ai}$ and $\Omega$ agree on pure
tensors, so they are equal by `PiTensorProduct.ext`. By the operator equality,

$$
\Omega(A_ax)=p_a\,\Omega\Bigl(\Bigl(\bigotimes_iB_{ai}\Bigr)x\Bigr)=p_a\,\Omega(x)
$$

for every vector $x$.
