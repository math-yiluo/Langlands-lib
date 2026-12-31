# Finiteness of discrete parameters over an elliptic pair

`discreteInduction` proves [`DiscreteInductionStatement`](DiscreteInduction.md).
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.8.4, p. 1118, fix an elliptic inducing pair in (1) and prove
finiteness of the resulting pairs $(\tilde L,\tilde\pi)$ in (2).
The proof keeps the twist $\nu$ as a third coordinate so that the affine
spaces in the paragraph following (2) can be obtained directly from the
triples. The conditions on induction and on the actions of normalizers
are the hypotheses in `DiscreteInduction`.

## Recovering the twist

Fix a Levi index $j$ and an action index $r\in W(j)$. Write $w=w(j,r)$
and $T=w^{-1}-1$ on the relative split space $A(j)$. If $Tx=0$, then
$w^{-1}x=x$, hence $wx=x$. By `fixed`, $x=0$. Thus $T$ is injective,
and `LinearMap.surjective_of_injective` gives surjectivity since $A(j)$
is finite dimensional.

Write $\ell_\nu$ for the linear form `lift j ν` of an allowed twist.
If $\nu$ and $\mu$ both satisfy the equation in `discrete` for $r$, then
for every $x\in A(j)$,
\[
 \ell_\nu(Tx)=\ell_\nu(w^{-1}x)-\ell_\nu(x)
 =\operatorname{shift}(j,r)(x)=\ell_\mu(Tx).
\]
Every vector is some $Tx$, so the two lifts coincide. Injectivity of
`lift j` gives $\nu=\mu$. This is the local lemma `twist_unique`.

## Counting triples and taking images

For each triple $(j,\pi,\nu)$, `central` places $\nu$ in `allowed j`.
Choose one witness $r$ from `discrete` and send the triple to $(j,r)$ in
$\sum_{j\in L} W(j)$. Equal images first identify the Levi indices and
then the chosen actions in the common fibre. By `twist_unique` the twists
agree, and `unique` at that Levi index and twist identifies the classes.
This gives an injection into a finite dependent sum, even if an individual
triple admits several witnesses.

Each pair has a witnessing twist, so it belongs to the projection of the
finite set of triples. The family `planes` is the image of the same set
under $(j,\pi,\nu)\mapsto\nu+\operatorname{direction}(j)$. Both sets
are therefore finite. Finally, if $(j,\pi,0)$ occurs and `direction j = ⊤`,
then every $x\in E$ satisfies $x-0\in\operatorname{direction}(j)$.
That triple contributes the whole parameter space.
