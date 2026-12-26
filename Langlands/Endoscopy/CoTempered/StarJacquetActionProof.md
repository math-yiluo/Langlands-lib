# Proof of finite support and the Jacquet operator construction

`starJacquetAction` proves `StarJacquetActionStatement`. It constructs the
multiplicity operators used in Definition C.2.1 and §§7.2–7.6 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3).

## Tensor cancellation

The private lemma `StarJacquetAction.cancel` treats a nonzero complex
representation $A$ of a group $Y$, a locally profinite group $L$ and a
surjective homomorphism $e : X \to Y \times L$. If the pullbacks along $e$ of
$A \boxtimes \sigma$ and $A \boxtimes \tau$ are equivalent for irreducible
classes $\sigma, \tau$ of $L$, then $\sigma = \tau$.

Let $F$ be the equivalence. Choose $x \neq 0$ in $A$ and a linear functional
$p$ on $A$ with $p(x) = 1$, and let $\mathrm{pr} : A \otimes \tau \to \tau$
be $a \otimes v \mapsto p(a)\,v$. This map commutes with $1 \otimes \tau(g)$.
For each $a \in A$, the map $v \mapsto \mathrm{pr}(F(a \otimes v))$
intertwines $\sigma$ and $\tau$: to see this at $g \in L$, lift $(1, g)$
through $e$, so that $F$ commutes with $1 \otimes g$ on both sides. If
$\sigma \neq \tau$, Schur's lemma for the irreducible models
(`TraceScalarProof.model_isIrreducible`, `TraceScalarProof.eq_of_equiv`)
makes each of these maps zero. Pure tensors span
$A \otimes \sigma$, so $\mathrm{pr} \circ F = 0$. But $F$ is surjective:
for a nonzero $v$ in the model of $\tau$, some $z$ satisfies
$F(z) = x \otimes v$, and then $\mathrm{pr}(F(z)) = v \neq 0$, a
contradiction.

## Finite support on one fiber

The private lemma `StarJacquetAction.fiber` takes a `TableLevi` from $H$ to
$H'$ satisfying `FiniteSeries`, an irreducible $\pi$ of $H$ and a nontrivial
model $Y$ of the general linear factor. It produces a finitely supported
function $f$ on the irreducibles of $H'$ such that for every $\tau$,
$Y \boxtimes \tau$ has multiplicity $f(\tau)$ in the normalized Jacquet
module of $\pi$.

Fix the composition series $s$ of the normalized Jacquet module given by
`FiniteSeries`. For each graded factor of $s$, the set of $\tau$ such that
the factor is equivalent to the pullback of $Y \boxtimes \tau$ has at most
one element, by tensor cancellation applied to the Levi identification. The
union of these finitely many sets is finite. Let $f(\tau)$ be the number of
graded factors of $s$ equivalent to that pullback, so $f(\tau)$ is the
multiplicity counted in $s$. If $f(\tau) \neq 0$, some factor is equivalent
to it, so $\tau$ lies in the finite union. The same series $s$ witnesses
`HasJordanHolderMultiplicity` for every $\tau$.

## The operators

The private lemma `StarJacquetAction.row` gives, for each label $\rho$,
length $d$ and table irreducible $u = (H, \pi)$, a finitely supported
function on `TableIrr B` that satisfies `TableJacquetData.Count` at every
argument. If some $H'$ has a chosen Levi at $H$ of rank `D.rank ρ`, apply the
previous step with $Y$ the segment model `D.seg ρ d`, which is nontrivial by
hypothesis. Then push the result into the summand of $H'$ with
`tableFiber`. At any other group $M$, `Tower.unique` shows there is no chosen
Levi from $H$ to $M$, so `Count` requires the value zero, which the extended
function takes off the summand of $H'$. If $H$ has no chosen Levi of that
rank at all, use the zero function.

`starJacquetAction` chooses these functions on basis elements and lets
`jac ρ d` be the natural-linear combination `Finsupp.linearCombination ℕ`.
On the basis vector at $u$ it returns the chosen function, which proves
`TableJacquetData.Actual`.

## Family, parity and endpoints

For a chosen Levi from $H$ to $H'$, `Tower.family` gives the family clause.
By `Tower.degree`, $\deg H = \deg H' + 2m$, which gives equal parities.

For `Reaches`, induct on the number $n$ of steps. At $n = 0$ the endpoint is
$H$ itself and the degree drop is zero. If $H'$ is reached in $n + 1$ steps
through $M$, the induction hypothesis gives
$\deg H = \deg M + n \cdot 2r$, where $r$ is the label's rank `D.rank ρ`.
`Tower.degree` gives $\deg M = \deg H' + 2r$, and the two add up to the
formula for $n + 1$. For a second endpoint $N$ reached through $M'$,
uniqueness at length $n$ gives $M' = M$. Then `Tower.unique`, applied to the
two chosen Levis of rank $r$ at $M$, gives $N = H'$.
