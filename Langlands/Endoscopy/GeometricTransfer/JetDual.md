# Annihilators of continuous equations on formal coefficient spaces

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.9, p. 140, need the annihilator of an intersection to equal
the sum of the annihilators **in the continuous dual**. The formal series
descriptions in I.5.2, pp. 124–125, and I.5.6, pp. 131–132, motivate the
following argument using the topology of coefficientwise convergence.
It applies whenever the test space has a continuous linear closed
embedding into a product of complex lines. The identification of a
particular orbital space with such a closed system of coefficients is
a separate hypothesis.

## Realization of linear functionals

Write $E'$ for the continuous complex dual of $E$. `Realized E` means
that every algebraic linear functional $\Phi$ on $E'$ is evaluation at
some $x\in E$.

For a finite family $f_i\in E'$, `interpolate` finds $x$ with
$f_i(x)=\Phi(f_i)$ for every $i$. Indeed, if a linear form with
coefficients $a_i$ annihilates the range of $x\mapsto(f_i(x))_i$, then
$\sum_i a_i f_i=0$. Applying $\Phi$ shows that the same linear form
annihilates $(\Phi(f_i))_i$. Algebraic double annihilation puts this
tuple in the range.

`realized_of_closedEmbedding` chooses such vectors indexed by finite
subsets of $E'$, ordered by inclusion. For each $f\in E'$ the value of
$f$ on this net eventually equals $\Phi(f)$. In particular, under a
continuous linear closed embedding $J:E\to\mathbb C^I$ each coordinate
of the image net converges. The image is closed, so the limit belongs
to it. The embedding then gives convergence in $E$ to some $x$, and
continuity gives $f(x)=\Phi(f)$ for every $f$. Injectivity of $J$ alone
gives separation by the coordinate forms (`separating_of_injective`).

## Pullback and simultaneous equations

`ann` takes the continuous annihilator of a subspace of $E$.
`vanishing` takes the common kernel of a subspace $D\subseteq E'$.
Under `Realized E`, `ann_vanishing` identifies the annihilator of this
kernel with $D$. To check membership in $D$, test against its algebraic
annihilator in $(E')^*$ and realize each test by an element of $E$.

For a continuous linear map $L:E\to F$, `pull` is precomposition.
When $F'$ separates points, the common kernel of its pullbacks is
$\ker L$. Thus `range_pull` identifies the pullbacks with
$\operatorname{ann}(\ker L)$ under `Realized E`. In particular,
`pull_surjective` gives surjectivity if $L$ is injective.

For any family $L_i:E\to F_i$ of continuous linear maps with separating
target duals, `ann_equations` proves

$$
 \operatorname{ann}\left(\bigcap_i\ker L_i\right)
 = \sum_i L_i^*(F_i').
$$

The common kernel of the algebraic sum on the right is the intersection
on the left, since vanishing on a vector is preserved by linear
combinations. Apply `ann_vanishing` once more. Every element of this
sum uses only finitely many summands.
