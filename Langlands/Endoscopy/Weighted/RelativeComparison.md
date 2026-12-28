# Equisingularity and transverse cycles

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.5(3), p. 305 use the equisingularity of a corresponding
geometric class to obtain equisingularity in each endoscopic term. The
following sufficient conditions separate the comparison of the Lie
actions from the deduction about connected centralizers. The two forms of
`FoldedValue` are motivated by the norms and doubled norms in I.1.6, p. 10.

## Cycles of the geometric action

Write $f=dy$ for the differential of an automorphism of $H$ over $K$,
and $M$ for a subgroup functor. A `TransverseCycle` of multiplier $r$
consists of a vector $v$, a positive length $n$ with $f^n v=rv$ and a
linear coordinate $a$ which vanishes on the tangent space of $M$ and on
$f^i v$ for $0<i<n$, with $a(v)\ne0$. One model is a cycle of root lines
outside the Levi with projection on the first line.

If $r=1$, the sum of the first $n$ iterates of $v$ is fixed by $f$ and
has coordinate $a(v)$. In characteristic zero for affine $H$ locally of
finite type, `Equisingular.fixed_mem` puts this sum in the tangent space of
$M$ whenever the connected fixed subgroup lies in $M$. This contradiction
proves `TransverseCycle.ne_one`.

`FoldedValue` allows a single cycle of multiplier $r$, or the value $r^2$
when there are cycles of multipliers $r$ and $-r$. These multipliers are
for the **actual differential**, including any signs in its action on root
lines. In the second case $r^2=1$ would make one of the two multipliers
one. The existence of the two cycles is a hypothesis in that case. The
norm list alone does not supply the differential or the coordinates.

## Two comparisons

Let $i:T\to G$ be a split torus map over $F$ fixed by $\sigma$ and let
$K/F$ be the extension used for the geometric class. `Comparison` has two
constructors.

* In the ordinary case a homomorphism $j:G_K\to H$ intertwines $\sigma_K$
  and $y$, and $j^{-1}M\subseteq Z_{G_K}(i_K)$. A fixed tangent vector
  maps into the tangent space of $M$, so `equisingular_of_fixed` applies
  to the torus centralizer. `equisingular_iff` and `delta_extension` then
  give nonvanishing of the transverse determinant over $F$.
* For an auxiliary comparison, every nonzero transverse vector is seen by
  some $K$-valued semilinear coordinate $q$ over the field inclusion.
  On the **entire** transverse space it must satisfy
  $q(d\sigma Z)=r q(Z)$ for a `FoldedValue` $r$. A nonzero fixed vector
  would force $r=1$. Thus `delta_ne_zero_iff` gives the same conclusion.

`ClassChart.Matched` asks for either comparison at the semisimple
specialization of one point over a label. `ClassChart.determinant`
identifies the resulting determinant with the value at the label.
This criterion assumes the indicated matching data. It does not construct
endoscopic data or prove that every matching admits these coordinates.
