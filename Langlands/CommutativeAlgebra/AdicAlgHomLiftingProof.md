# Adic lifting by normalization of an integral diagonal

`Langlands.CommutativeAlgebra.adicAlgHomLifting` proves
[`AdicAlgHomLiftingStatement`](AdicAlgHomLifting.md). Write $s$ for the image
of $t$ in $C$ and $I=(s)$. For $d<n$, every $R$-algebra map
$f:A\to C/I^{n+d}$ determines a unique $R$-algebra map $g:A\to C$ with the
same reduction modulo $I^n$.

The proof uses the tensor correction suggested by the statement, with a
normalization that makes the corrected linear map preserve $1$ exactly.
Fix an integral diagonal $e\in A\otimes_R A$. Thus
$(1\otimes x)e=(x\otimes 1)e$ for all $x$, and multiplication sends $e$
to the image of $t^d$ in $A$.

## A regular denominator

For linear maps $F,H:A\to C$, let $P_{F,H}$ be the linear map on the tensor
square taking $a\otimes b$ to $F(a)H(b)$. If $F,H$ reduce to the same algebra
map modulo an ideal $J$, then
$$
P_{F,H}(e)\equiv s^d\pmod J.
$$
Indeed, on pure tensors the evaluation agrees modulo $J$ with $F$ applied
after multiplication. Tensor induction extends the congruence to $e$, and
$F(t^d\cdot 1)=s^d F(1)\equiv s^d$ (`pair_mod`).

Whenever $J\subseteq I^{d+1}$, the evaluation is $s^d(1+u)$ for some
$u\in I$. Adic completeness puts $I$ in the Jacobson radical of $C$, so
$1+u$ is a unit. As multiplication by $s$ is injective, this evaluation
is regular and generates $I^d$ (`generator`).

## Improving an approximation

Set $J=I^{n+d}$ and $K=I^n$. Projectivity gives an $R$-linear lift $F:A\to C$
of $f$. In particular, $F(1)-1$ and the defects
$D(x,a)=F(x)F(a)-F(xa)$ belong to $J$. Write $P=P_{F,F}$, $p=P(e)$ and
$S(x,y)=P((x\otimes y)e)$. By the preceding argument, $p$ is regular and
$J=(p)K$.

In `first_error`, the difference $S(x,1)-pF(x)$ belongs to $J$, since the
contribution of a pure tensor $a\otimes b$ is $-D(x,a)F(b)$. Thus one can
choose $G(x)$ satisfying
$$
pG(x)=S(x,1), \qquad G(x)-F(x)\in K.
$$
Cancellation of $p$ proves linearity of $G$ and gives $G(1)=1$ from
$S(1,1)=p$.

The crucial estimate in `mixed_error` is
$$
M=S(x,y)-S(1,y)F(x)-(S(x,1)-pF(x))F(y)\in J^2.
$$
For a pure tensor the expression factors as $D(x,a)D(y,b)$, and the
expression is additive in the tensor. Now the diagonal relation gives
$S(1,y)=pG(y)$ and $S(x,y)=pG(xy)$. Substituting and rearranging yields
$$
p\bigl(G(x)G(y)-G(xy)\bigr)
 = p\bigl(G(x)-F(x)\bigr)\bigl(G(y)-F(y)\bigr)-M.
$$
Both terms on the right lie in $(p)K^2$, since $J^2\subseteq JK=(p)K^2$.
Cancelling $p$ puts the new defect in $K^2=I^{2n}$ (`normalize`). As
$2n\ge n+1+d$, reduction gives an algebra map modulo $I^{n+1+d}$ that
agrees with $f$ modulo $I^n$ (`improve`).

## Passing to the limit and proving uniqueness

Starting with $f$, iterate `improve` at $n+k$ for $k=0,1,\ldots$. Each map
has values modulo $I^{n+k+d}$. Its reduction modulo $I^{n+k}$ agrees with
the next map at that level. In `exists_lift`, the compatible reductions
give a ring map to $C$ by `IsAdicComplete.StrictMono.liftRingHom`. Its
compatibility with the $R$-algebra structures holds at every level and
therefore in $C$ by separatedness. The initial reduction gives the required
agreement with $f$.

Finally, if two algebra maps $g,h:A\to C$ agree modulo $I^n$, the mixed
evaluation $P_{g,h}$ is the algebra map `Algebra.TensorProduct.productMap`.
Since $n\ge d+1$, its value on $e$ is regular by the same denominator
argument with $J=I^n$. Applying it to the diagonal relation yields
$P_{g,h}(e)(h(x)-g(x))=0$ for every $x$. Cancellation gives $g=h$
(`unique`).
