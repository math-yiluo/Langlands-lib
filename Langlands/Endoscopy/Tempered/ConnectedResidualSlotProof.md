# Residual transfer on all connected models

`Langlands.Endoscopy.Tempered.connectedResidualSlot` proves
[`ConnectedResidualSlotStatement`](ConnectedResidualSlotStatement.md).
The proof keeps the full list of connected models, including any two in the
same outer orbit. This permits arbitrary tests on the identity subgroup.

The conventions come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv 2410.13504v3. The support and index in ECR2 are on p. 22. Remark 1.6.2
(pp. 22–23) explains restriction and averaging for the even orthogonal group.
Lemma 6.3.1(1) (pp. 106–107) uses residual ECR2 for the paired operator, and
§D.2 (pp. 181–182), especially Remark D.2.2, describes the index normalization
on connected tests. The argument below isolates the residual calculation at
the identity under the stated splitting, matching and label hypotheses.

## Signs, extensions and coefficients

Write $L$ for `residualGroup B x`, $d(b,k)$ for the tag of summand $k$ in
the restriction of occurrence $b$, and $a_d$ for `label d`. Every $d$ occurs,
so $a_d$ equals a full pairing value at $s$. By `B.Paired x` this is $1$ or
$-1$. Thus $a_d^2=1$, and the proof takes $p_d$ to be the complex unit with
both value and inverse $a_d$. Since $\beta(\eta h)=\beta h$ and $\beta$ is
injective, $\eta h=h$. The identity on the space of $\pi_d$ therefore gives
an extension $T_d$ with underlying linear map $1$.

Let $e$ be the row index `ECR.Kind.index`. The coefficient is
\[
 c_d=e^{-1}\sum_b\sum_k \mathbf{1}_{d(b,k)=d}.
\]
The inner count and the sum over occurrences are casts from the natural
numbers. If the count vanished, `Finset.sum_eq_zero_iff` applied twice would
make the term at a realizing pair zero, though that term is one. Also $e$ is
two for even orthogonal groups and one otherwise. Hence $c_d\ne 0$. The
positive degree hypothesis allows the interpretation of $e$ as the subgroup
index by `PacketTable.components` and `PacketTable.group_eq`. The Lean proof
works directly with the row index and does not use this comparison.

## Existence of a match

For $f$ on $H$ put $f'=f\circ\beta^{-1}$ on $L$. The full test
$\varphi=\texttt{cosetTest}(1,f')$ is the extension of $f'$ by zero.
In the even orthogonal case `s.property` places $s$ in the determinant
kernel, so vanishing off $L$ gives precisely the required support.
The matching hypothesis supplies an endoscopic sum of size one or an
allowed size for $\varphi$. Use a single term of coefficient one in the
outer linear combination of `ResidualMatch`, keeping this entire inner sum.
Its summed endoscopic value is a match for $f$.

## Character identity for every match

Take the identity automorphism of $L$ and the identity extensions of all
$\rho_d$. The given splittings define `ResidualRestriction` with every tag
`some (tag b k)`. The resolution of the identity is `Splitting.total`.
For inclusion $i_{bk}$ and projection $q_{bk}$, the diagonal block is
\[
 q_{bk}\,\mathrm{packetRep}_b(1)\,i_{bk}=q_{bk}i_{bk}=1
\]
by `Splitting.retract`. Transport along the given summand equivalence still
gives the identity. Thus the scalar $\delta$ in `ResidualRestriction.fixed`
is one, and the required sign equality is exactly the label hypothesis.

For any `ResidualMatch` at $f'$ with value $z$, apply
[`residualTransfer`](ResidualTransferProof.md) with this restriction,
representative $1$, the supplied lower-degree ECR2 and tensor relations,
and the zero Arthur element. Its weights equal $c_d$ by injectivity of
`some`. Its identity applies to every permitted linear combination of
matches, independently of the witness constructed above.

Write $E_d$ for the equivalence from $\pi_d$ to $\rho_d\circ\beta$.
`twistedDistribution_eq_of_equivalent` for $E_d^{-1}$ and
`LinearEquiv.conj_id` identify the trace for $\pi_d$ with the trace for
$\rho_d\circ\beta$ on $f$. Then `twistedDistribution_comp_equiv` identifies
the latter with the trace for $\rho_d$ on $f'$ with measure $\beta_*\mu=\nu$.
This gives the asserted sum $\sum_d c_d p_d\,\mathrm{tr}(\pi_d(f)T_d)=z$.

## Preservation of Whittaker functionals

The zero functional is fixed. For a nonzero $(N,\psi)$-functional $\ell$ on
$\pi_d$, the lemma `generic_of_axis` takes $\ell'=\ell\circ E_d^{-1}$.
For $u\in U$, use $\beta(\mathrm{axis}(u))=u$ and the intertwining property
to get
\[
 \ell'(\rho_d(u)v)=\ell(\pi_d(\mathrm{axis}(u))E_d^{-1}v)
   =\psi(\mathrm{axis}(u))\ell'(v)=\chi(u)\ell'(v).
\]
If $\ell'$ vanished, evaluation at $E_dx$ would give $\ell(x)=0$ for every
$x$. Hence the functional space of $\rho_d$ is nontrivial, so the generic
label hypothesis gives $a_d=1$. Now $\ell\circ(p_d T_d)=\ell$. This argument
applies to each model separately and needs no uniqueness of a generic model.
