# Descent of transfer to orbital quotients

`Langlands.Endoscopy.SimultaneousTransfer.transferDescent` proves
[`TransferDescentStatement`](../SimultaneousTransfer.md#orbital-coordinates-and-descent).
For one matching datum `m` between test families $A$ and $B$, the hypotheses
`m.ExistsMatches` and `m.Determines` yield a unique complex linear map
$T\colon A.Q\to B.Q$ satisfying the matching equations. This is the linear
step for each datum in simultaneous transfer. The description of the joint
image is a separate assertion.

Write $q_A,q_B$ for the class maps and $E_j$ for the evaluation on $B.Q$ at
$j\in m.\mathrm{regular}$. The key point is that these selected evaluations
separate classes. Indeed, if $E_j(x)=E_j(y)$ for every such $j$, choose
representatives $x=q_B(g)$ and $y=q_B(g')$. Each selected orbital form
vanishes on $g-g'$. By `m.Determines`, this difference lies in the full
stable kernel, which is the kernel of $q_B$ by
[`Tests.ker_classOf`](../SimultaneousTransferQuotient.md). Hence $x=y$.
This proves `Matching.Determines.eq_of_eval_eq`.

For each source test $f$, choose a match $g_f$ using `m.ExistsMatches` and
set $t(f)=q_B(g_f)$. If $R_j$ denotes `m.row j`, then

$$
E_j(t(f))=R_j(f).
$$

Separation makes $t(f)$ independent of the choice. Since both $R_j$ and
$E_j$ are linear, $t(f+f')$ and $t(f)+t(f')$ have the same evaluations,
as do $t(cf)$ and $c\,t(f)$. Thus $t$ defines the linear map $L$ in the
proof. No linearity of the chosen representatives is required.

If $f\in A.\mathrm{kernel}$, every source orbital form vanishes on $f$.
Expanding $R_j$ as the sum over the finite support of `m.coeff j` gives
$R_j(f)=0$ term by term (`Matching.kernel_le_ker_row`). Separation now
gives $L(f)=0$. The quotient lift `A.kernel.liftQ` therefore defines $T$
with $T(q_A(f))=L(f)$, so the displayed equation gives `m.IsTransfer T`.
For any other transfer $S$, the classes $S(q_A(f))$ and $T(q_A(f))$ have
identical selected evaluations. They agree by separation, and surjectivity
of $q_A$ gives $S=T$.
