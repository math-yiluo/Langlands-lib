# Schur comparison and the extension product law

`leviSigned` proves the [Levi comparison](LeviSignedAction.md).
`Twists.signed_mul` and `Twists.signed_intertwine` specialize
[`signedTensor`](SignedTensorProof.md) to the models of `R.linear`. The
multiplication on `p.Weyl` already uses destination signs. On binary pure
tensors the residual entry is unchanged, so the two identities pass to
$T_w=A_w\otimes 1$ by tensor induction.

In particular $T_1$ is an invertible idempotent. Cancelling it gives
`Twists.levi_one`. Thus even a single comparison $E_{1,b}=z T_1$
yields $E_{1,b}v=zv$ for every inducing vector by `ScalarAt.one_apply`.
This step uses neither admissibility nor irreducibility. These hypotheses
enter when establishing that a comparison scalar exists.

Writing $\alpha$ for the lift action, view $T_w$ as an equivalence $F$ from
$\pi\circ\alpha^{-1}$ to $\pi$ by evaluating the intertwining identity at
$\alpha^{-1}(m)$. Then $E_{w,a} F^{-1}$ is an endomorphism of $\pi$.
`admissibleSchur_scalarEndomorphism` makes it scalar. Evaluating the result
at $Fv$ gives the asserted comparison on the original space.

The change of representative identity follows by intertwining at $l^{-1}$
and cancelling $\pi(l)\pi(l^{-1})$. It holds for every Levi element $l$,
including a change in the residual component.

For the last implication, assume the comparison scalar for each $w,a$ is
the value $\chi_k(a)$ of a single occurrence character. Evaluation on
binary pure tensors gives the residual formula. The character sends $a+a'$
to the product of its values. Pulling the second scalar through the first
map and using `Twists.levi_mul` gives

$$
 E_{w,a} E_{w',a'} v
 = \chi_k(a)\chi_k(a') T_w T_{w'} v
 = \chi_k(a+a') T_{ww'} v
 = E_{ww',a+a'}v .
$$
