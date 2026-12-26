# Lifting points near the image of a generic isomorphism

`CongruenceLift.lift` is an algebraic step for comparing two affine models
over a curve. It adapts the denominator argument in
`Langlands.GroupScheme.Loop.DeepLifting` to a principal open of any domain
and to approximation by an arbitrary image point.

Let $R$ be a domain, $0\ne r\in R$, and $f:A\to B$ an $R$-algebra map
inducing bijections on points of every $R$-algebra in which $r$ is a unit.
Suppose $B$ is flat of finite type over $R$. There is one $n$ such that for
any flat $R$-algebra $T$, any $y:A\to T$ congruent modulo $r^nT$ to $ef$
for some $e:B\to T$ admits a unique factorization through $f$.

Apply the hypothesis to $A[1/r]$ to get an inverse on coordinates there.
Clear denominators for finitely many generators $b$ of $B$ simultaneously.
The resulting identities $f(a)=r^n b$ hold in $B$ by flatness and uniqueness
over $B[1/r]$. The lift of $y$ over $T[1/r]$ must send $b$ to $y(a)/r^n$.
Since $y(a)-r^n e(b)\in r^nT$, this value belongs to the image of $T$.
The entire lift therefore lands in that image. Flatness makes the map
$T\to T[1/r]$ injective, giving descent and uniqueness.
