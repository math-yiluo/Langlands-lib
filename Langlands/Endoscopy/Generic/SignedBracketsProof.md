# Proof of the commutator identities in signed coordinates

`signedBrackets` proves `SignedBracketsStatement` from
`Langlands.Endoscopy.Generic.SignedBrackets`. It imports `signedTrace`
(module `SignedTraceProof`) and `signedShift` (module `SignedShiftProof`).
Write $M=X\times Y$ for the moving summand, so that
$i:M\times T\to M_{n+1}(E)$.

## The two forms

The coordinate formula for $S$ says that $i(m,0)$ is fixed by $S$ and $i(0,t)$
is negated by it. `signedTrace` makes the two eigenspaces orthogonal for the
trace form $B$, so $B(i(m,0),i(0,t))=0$. The private lemma
`SignedBrackets.splitForm` takes a symmetric nondegenerate form on the target
of a linear equivalence $i:M\times T\to A$ with this orthogonality. It pulls
the form back along the two inclusions to $\gamma$ on $M$ and $\beta$ on $T$.
Then $B(iu,iv)=\gamma(u_1,v_1)+\beta(u_2,v_2)$, and both forms are symmetric.
A vector in the radical of $\gamma$ or $\beta$ pairs to zero with every
vector of $M\times T$. Nondegeneracy of $B$ and injectivity of $i$ make it
zero. Here $\beta_0$ is the pullback of $B$ along $i$. Setting $u=(0,z)$ in
the sum formula gives $\beta_0((0,z),y)=\beta(z,y_2)$.

## The brackets

The private definition `SignedBrackets.commutator` transports the matrix
commutator: $b(u,v)=i^{-1}(iu\,iv-iv\,iu)$. It is bilinear, and $b$ in the
statement is its underlying biadditive map. The private lemma
`SignedBrackets.grade` combines $S(ab)=S(b)S(a)$ from `signedTrace` with the
coordinate formula for $S$. It shows that $b((0,v),(0,w))$ has zero
$M$-component and $b((0,v),(w,0))$ has zero $T$-component. In each case the
component equals its own negative, and it vanishes because $2\ne0$ in
characteristic zero. The bracket $b'$ is the $T$-component of
$b((0,v),(0,w))$, so $b((0,v),(0,w))=(0,b'(v,w))$. The maps are
$d(m)=b((0,z),(m,0))_1$ and $d'=b'(z,-)$. Since $i(0,z)=Z$,
$i(0,d'v)=[Z,i(0,v)]$ and $i(dm,0)=[Z,i(m,0)]$.

## The pairing identities

The cyclicity $B([Z,X],Y)=B(Z,[X,Y])$ of `signedTrace` gives
$\beta_0((0,z),b(u,w))=\beta_0(b((0,z),u),w)$. Here $b((0,z),u)=(du_1,d'u_2)$,
and the sum formula gives
$\beta_0((0,z),b(u,w))=\gamma(du_1,w_1)+\beta(d'u_2,w_2)$. Taking $u$ and $w$
in $T$ and using $b((0,v),(0,w))=(0,b'(v,w))$ gives
$\beta(d'v,w)=\beta(z,b'(v,w))$. Antisymmetry of $b$ makes both
$\gamma(dv,w)$ and $\beta(d'v,w)$ skew.

Write $p((x,y),t)=((x,0),qt)$, so $i\circ p=P\circ i$ by hypothesis.
`signedShift` gives $\operatorname{tr}(Z[PX,Y])=\operatorname{tr}(Z[X,Y-PY])$.
Applying the field trace and transporting by $i$ gives
$\beta_0((0,z),b(pu,w))=\beta_0((0,z),b(u,w-pw))$. Restricted to the moving
summand this is $\gamma(d(x,0),w)=\gamma(d(x,y),(0,w_2))$. Restricted to $T$ it
is $\beta(d'(qv),w)=\beta(d'v,w-qw)$. Idempotence of $P$ from `signedShift`
transports to $q(qv)=qv$.

## Kernels

If $d(x,y)=0$ or $d'v=0$, the matrix $i((x,y),0)$ or $i(0,v)$ commutes with
$Z$. By `signedShift`, $P$ kills it, so $p((x,y),0)=0$ or $p(0,v)=0$. This
gives $x=0$ or $qv=0$. Finally, if $qv=0$ then $P(i(0,v))=0$, and `signedShift` gives
$\operatorname{tr}(Z\,i(0,v))=0$. Hence $\beta(z,v)=B(Z,i(0,v))=0$.

The main theorem raises `maxHeartbeats` to a finite limit for elaboration.
