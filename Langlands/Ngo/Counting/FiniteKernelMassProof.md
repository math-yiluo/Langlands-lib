# Summing a character over the lifts of a twist

`Langlands.Ngo.Counting.finiteKernelMass` proves
[`FiniteKernelMassStatement`](FiniteKernelMass.md), the finite quotient
calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010),
proof of Proposition 8.2.7, printed pp. 147–149. The proof counts all
lifts in a fibre, with the automorphism factors supplied by
[`actionFiber`](../../CategoryTheory/ActionFiberProof.md).

## Twisted points and finiteness

Write $N=\ker\pi$ for the finite kernel of the surjection $\pi:P\to Q$.
The map in `liftTwists` takes $(m,p)$ to $(m,\pi(p))$. It commutes with
changes of trivialization because $\pi s=t\pi$ and the action of $P$ on
$M$ factors through $Q$. For $y=(m,q)$ choose $p$ with $\pi(p)=q$.
The equality $q\cdot\tau(m)=m$ then holds with $q$ replaced by any lift
$kp$ acting through $P$. Thus $e_y(k)=(m,kp)$ is a bijection from $N$ to
the fibre over $y$. Its inverse sends $(m,p')$ to $p'p^{-1}$.

The lemma `finiteImage` transfers finiteness from the source groupoid to
the target. The map on isomorphism classes is surjective since every
object lifts. Fix one lift $x$ of $y$. Choosing a lift of each arrow label
embeds $\operatorname{Aut}(y)$ into

$$
\coprod_{z\in f^{-1}(y)}\operatorname{Hom}(x,z).
$$

Indeed, the lifted label determines an endpoint $z$ in the fibre and
projects back to the original label. Each nonempty hom set in this finite
family is in bijection with $\operatorname{Aut}(x)$ by composition with
an isomorphism. Hence the target automorphism group is finite too.

## The projected class

By [`twistQuotient`](../../GroupTheory/TwistQuotientProof.md) there is a
surjection $\rho$ on torsion coinvariants sending $[p]$ to $[\pi(p)]$.
Define $\mathrm{cl}'(y)=\rho(\mathrm{cl}(e_y(1)))$. For every lift $x$
of $y$ the underlying coinvariant of $\rho(\mathrm{cl}(x))$ is $[q]$,
so the class is independent of the lift. Any arrow downstairs can be
lifted from the chosen source lift by lifting its label. Invariance of
$\mathrm{cl}$ along that arrow and independence at the endpoint prove
invariance of $\mathrm{cl}'$.

## The two character sums

For a pullback $\chi\circ\rho$, each lift of $y$ contributes
$\chi(\mathrm{cl}'(y))$. The fibre sum is therefore $|N|$ times the target
weight. This is exactly the hypothesis of `actionFiber`, which cancels
$|N|$ in the denominator and gives equality of the two weighted masses.

If $\kappa$ does not descend, the criterion in `twistQuotient` gives
$k\in N$ with $\kappa([k])\ne 1$. Write $F(d)=\kappa(\mathrm{cl}(e_y(d)))$.
Multiplication of twists gives $F(kd)=\kappa([k])F(d)$. Since $d\mapsto kd$
permutes $N$, the sum of $F$ equals itself multiplied by $\kappa([k])$.
The lemma `sum_vanish` concludes that this sum is zero. Applying
`actionFiber` with the zero target weight gives vanishing of the source
mass. The argument takes place in a characteristic-zero field and uses
no geometric identification of $N$ or orbital integral formula.
