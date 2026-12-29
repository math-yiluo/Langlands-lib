# Simultaneous interpolation with prescribed units

`Interpolation.exists_glue` supplies the scalar step in the proof of adelic
detection. Fix the place embeddings, a finite index $j$, its field $E$, and
$Q=\operatorname{Gal}(E/F)$, identified with the quotient at $j$. Write
$\delta_v$ for the map from the absolute local Galois group to $Q$, and
$e_v$ for the chosen embedding of $E$ into $\overline{F_v}$.

Given finitely many units of $\bar F\otimes_F\mathbb A_F$ fixed by the
subgroup at $j$, the lemma chooses homomorphisms $R_v$ on
$\overline{F_v}^{\times}$ fixing the specializations of all those units.
For **every** family of functions $f_v:Q\to\overline{F_v}^{\times}$ with
$\sigma f_v(g)=f_v(\delta_v(\sigma)g)$, a single geometric adelic unit then
has evaluations $R_v(f_v(g))$ at every place and translate. `Glues` expresses
this with functions on the global Galois group constant on quotient fibers.

## Reconstructing a tensor

`interpolate` uses the trace-dual calculation of
`Langlands.Stabilization.Elliptic.AdelicTorusScalars` with the given embeddings
and quotient. For scalar functions with the same equivariance, suppose all
values belong to the image of $\mathcal O_{E_w}$ at almost every finite $v$,
where $w$ is selected by the embedding. For $a\in E$, the sum
\[
  \sum_{g\in Q} e_v(g(a)) f_v(g)
\]
is fixed by the absolute local Galois group by reindexing. It descends to
$F_v$. Each conjugate of $a$ is integral almost everywhere, and integrality
descends along $F_v\to E_w$. These sums therefore give an adele $y(a)$.
For a basis $b_i$ of $E/F$ with trace dual $b_i^*$, use the tensor
$\sum_i b_i\otimes y(b_i^*)$. Its evaluation at $h$ is $f_v(h)$ because
$\sum_i h(b_i)g(b_i^*)$ is the Kronecker delta. `orthogonal` proves this
by reversing the matrix product giving the trace pairing, using that the
Galois group has order $[E:F]$.

## Making the values integral

Equivariance forces each value to be fixed by $\ker\delta_v$. At a finite
place, automorphisms over $E_w$ restrict trivially on $E$ by
`Index.toGal_finite`, so their fixed values lie in the image of $E_w$.
At an unramified place choose a
uniformizer $\pi$ coming from $F_v$. On $E_w^\times$ send $a$ to
$a\pi^{n(a)}$, where $n$ is the additive exponent of the multiplicative
valuation, so $n(\pi)=-1$. This homomorphism lands in the valuation units,
fixes them and commutes with local Galois action. `extend_units` extends it
into $\overline{F_v}^{\times}$ on the whole local multiplicative group by
`Resolution.Points.pull_surjective_algClosed`. Equivariance is needed only
on the subgroup where the formula holds.

The prescribed units and their inverses descend to tensors over $E$ by
`exists_upTensor`. Tensor induction gives integrality almost everywhere.
Thus at all but finitely many finite places the extension is unramified and
the projection fixes every prescribed value. Use the identity at the
remaining places, including all infinite places. Finally `glue_of_integral`
reconstructs tensors for the modified values and their inverses separately.
Joint injectivity of geometric evaluations shows their product is one.
