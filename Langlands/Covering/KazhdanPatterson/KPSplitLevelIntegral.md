# Integrating through a split projection

Let $p:E\to A$ be a continuous group homomorphism with continuous section
$s$ that is a homomorphism and centralizes the kernel. Let $L$ be a compact
subgroup of the kernel containing a relative neighborhood of one. This
models the infinite projection of the adelic cover with a choice of finite
level. The subgroup `kpSplitLevel` is
$$W=\{x\in E:s(p(x))^{-1}x\in L\}.$$
The commutation hypothesis gives the subgroup laws. This subgroup contains
both $L$ and $s(A)$. It is closed by continuity and compactness of $L$,
and open by the neighborhood hypothesis. For compact $S\subset A$ the
intersection $p^{-1}(S)\cap W=s(S)L$ is compact. Hence a continuous compactly
supported $f$ on $A$ gives a continuous compactly supported test
$1_W(f\circ p)$ on $E$.

For Haar measure $\mu$ on $E$, `isHaarMeasure_kpSplitLevel` proves that
$\nu=p_*(\mu|_W)$ is Haar. The compact preimage calculation gives finiteness
on compact sets, translation by $s(a)$ gives left invariance, and every
nonempty open set pulls back to a nonempty relatively open set in the open
subgroup $W$.

Suppose also that $A$ is locally compact and second countable. For a given
Haar measure $m$ on $A$, write $m=c\nu$ with $c>0$. Then
`exists_kpSplitLevel_integral` gives
$$\int_A f(a)u(s(a))\,dm(a)=c\int_E 1_W(x)f(p(x))u(x)\,d\mu(x)$$
for continuous complex $f$ and a function $u$ into a complex normed space
that is right $L$-invariant with $u\circ s$ continuous. Indeed on $W$ one
has $u(x)=u(s(p(x)))$. The identity uses the Lean Bochner integral convention
and makes no assertion of integrability for general $f$.
