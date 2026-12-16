# A highest derivative in the positive cone

`CuspidalDerivative` isolates two one-step inputs in the proof of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Lemma C.2.2](https://arxiv.org/abs/2410.13504v3). The result is an algebraic implication for arbitrary endomorphisms of a free commutative monoid. The label set $A$ can contain the irreducibles at all the ranks under consideration. Write $[p]$ for the basis vector at $p$.

For a fixed cuspidal $\rho$ which is not conjugate-self-dual, $F$ models a single $\rho$-derivative and $G$ induction by $\rho$. Assume the following.

* $F(Gv)=G(Fv)+v$. This is the single-cuspidal specialization suggested by Theorem C.1.1. The inducing cuspidal can contribute to the selected Jacquet term in its original orientation. Its conjugate dual has a different label.
* If $F[p]$ is nonzero, it has a constituent $[r]$ with $[p]\le G[r]$. In the representation-theoretic application this uses an irreducible quotient in the relevant Jacquet module and Frobenius reciprocity.

The last two theorems additionally assume that each multiplicity of $F^k[p]$ is divisible by $k!$, as supplied by integrality of the divided derivative in Appendix C.2. The module does not prove these inputs for representations.

## Calculation

`pow_induce` proves $F^{n+1}G=GF^{n+1}+(n+1)F^n$ by induction. If $Fv=0$, `reduced_induce` gives $FG^{n+1}v=(n+1)G^nv$, hence `factorial` gives $F^nG^nv=n!v$.

Suppose $F^{k+1}[p]=0$ and $F^k[p]\ne0$. For $k=n+1$, choose the one-step constituent $r$. Positivity of every natural linear map on the free monoid gives $F^{n+1}[r]=0$. If $F^n[r]=0$ as well, `pow_induce` would force $F^{n+1}G[r]=0$, contradicting $[p]\le G[r]$. Thus $r$ has order exactly $n$. Induction in `extract` yields a reduced $q$ with

$$[q]\le F^k[p],\qquad [p]\le G^k[q].$$

The second bound and `factorial` imply $F^k[p]\le k![q]$. The first and divisibility force equality (`highest`). In `unique`, if $F^k[p']=F^k[p]$, the same extraction applies to $p'$ and the bound forces the same $q$. Distinct labels would give $[p]+[p']\le G^k[q]$. Applying $F^k$ and evaluating at $q$ contradicts the factorial bound. These arguments include order zero.
