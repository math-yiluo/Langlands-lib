# Whittaker spaces in finite Levi coordinates

`Langlands.Endoscopy.Tempered.leviGenericMember` proves
[`LeviGenericMemberStatement`](LeviGenericMemberStatement.md). The main step
identifies the full space of Whittaker functionals with that of a single
distinguished factor when every other factor has a Whittaker line. The same
argument gives the dimension for a cycle by distinguishing its first copy.

In AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix D.2, pp. 181–182, the
supplementary assumptions give a unique generic member of the Levi packet
with trivial pairing. The theorem here explains how to obtain that property
for a family in the stated product coordinates from the residual family.
Identifying the packet and its pairing with these data, applying heredity to
parabolic induction and computing the scalar on the induced generic
constituent are separate steps.

## Restricting to a single factor

Fix a member, suppress its index, and choose the given intertwining
isomorphism $e$ from $\pi$ to the external tensor product of the $\rho_i$
pulled back along $\alpha$. Write $L_i$ for the space of
$(N_i,\psi_i)$-functionals of $\rho_i$. For each $i\ne r$, `line_test`
chooses a generator $\omega_i$ of $L_i$ and rescales a vector on which it is
nonzero to obtain $w_i$ with $\omega_i(w_i)=1$. Thus any element of $L_i$
vanishing at $w_i$ is zero. No such choice is required at $r$.

Let $t(y)=\bigotimes_i y_i$ and let $y[i:=z]$ replace entry $i$ by $z$.
For a $(U,\chi)$-functional $f$ put $\Omega=f\circ e^{-1}$. Each slice

$$
z\longmapsto\Omega\bigl(t(y[i:=z])\bigr)
$$

is linear by `MultilinearMap.toLinearMap` and belongs to $L_i$. Indeed,
`external_mulSingle` and `map_slot_tprod_update` show that the axis of
$n\in N_i$ replaces $z$ by $\rho_i(n)z$. Intertwining by $e^{-1}$ and the
equivariance of $f$ then multiply the value by
$\chi(\mathrm{axis}_i(n))=\psi_i(n)$.

In `residual_slice_equiv` the linear map $D$ takes $f$ to the slice with
$i=r$ and $y=w$. Its value is independent of the unused entry $w_r$.
If $Df=0$, fix an arbitrary tuple $y$. In `zero_of_residual_slice` we use
$y_i$ on $\{r\}\cup S$ and $w_i$ elsewhere, where $S$ ranges over finite
sets avoiding $r$. For $S=\varnothing$ the value of $\Omega$ on this tensor
is zero by $Df=0$. To insert a fresh $i\ne r$, the slice in that position
already vanishes at $w_i$, so it vanishes at $y_i$ as well. Taking all
indices other than $r$ gives $\Omega(t(y))=0$. Pure tensors determine a
linear form by `PiTensorProduct.ext`, hence $\Omega=0$ and $f=0$.

## Extending a residual functional

For $u\in U$ the subgroup hypothesis gives $n_i=\alpha(u)_i\in N_i$.
`character_on_axes` constructs, for each finite set $S$, an element of $U$
with coordinates $n_i$ on $S$ and identities elsewhere, having character
value $\prod_{i\in S}\psi_i(n_i)$. Start with the identity and multiply on
the left by the axis of $n_i$ at each new index. For the full index set,
injectivity of $\alpha$ identifies the element with $u$. This proves
$\chi(u)=\prod_i\psi_i(n_i)$ without assuming commutativity of $U$.

Given $k\in L_r$, put $\ell_r=k$ and $\ell_i=\omega_i$ elsewhere. Take
$F$ to be `FiniteTensor.productFunctional` for these forms. On pure tensors
`productFunctional_tprod` gives

$$
F\bigl(t((\rho_i(n_i)y_i)_i)\bigr)
=\prod_i\bigl(\psi_i(n_i)\ell_i(y_i)\bigr)
=\chi(u) F(t(y)).
$$

`product_covariance` extends the product identity to all tensors. Thus
$F\circ e$ is a $(U,\chi)$-functional and $D(F\circ e)=k$, since the factors
away from $r$ all evaluate to one. This gives surjectivity and identifies
the inverse of $D$. The equivalence depends on the choices, and $L_r$ may
have any dimension.

## Cycles and families

For $n+1$ copies, the nonzero spanning functional gives dimension one for
a single copy by `finrank_eq_one_iff'`. Use the identity group coordinates,
the single-entry axes of `cycleSubgroup` and `cycleCharacter_mulSingle`.
Distinguishing $0\in\mathrm{Fin}(n+1)$ gives a linear equivalence to the
single-copy space, hence dimension one even for $n=0$.

For each family member $a$, `change_residual_coordinates` uses the given
intertwiner $d$ from $\rho_{a,r}$ to $\sigma_a\circ\beta$. Pullback by $d$
maps the $(U_0,\chi_0)$-space into $L_r$ because for $n\in N_r$ we have
$\beta(n)\in U_0$ and $\mathrm{axis}_0(\beta(n))=n$ by injectivity of
$\beta$. Conversely, pullback by $d^{-1}$ takes $L_r$ into the residual
space by the action and character identities on $\mathrm{axis}_0(u)$ for
$u\in U_0$. Lean restricts the dual equivalence to these subspaces, then
composes its inverse with $D$.

The resulting equivalence preserves and reflects nontriviality for every
$a$. The unique generic index supplied by `Generic.SmoothStrong` for the
residual family is therefore generic for the Levi family, and every generic
index of the latter equals it. Its pulled-back label at $z$ is the original
label at $q(z)$, which equals one for every $z$.
