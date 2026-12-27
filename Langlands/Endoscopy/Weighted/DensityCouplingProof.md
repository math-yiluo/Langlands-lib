# Density coupling with a measurable diagonal

This module proves `MeasurableDiagonal.DensityCouplingStatement` from
`Langlands.Endoscopy.Weighted.DensityCouplingMeasurableDiagonal` as the theorem
`Langlands.Endoscopy.Weighted.Unramified.MeasurableDiagonal.densityCoupling`, for arbitrary
universe levels `u` and `v`. The first conjunct is `equalMassJoint` from
`Langlands.Endoscopy.Weighted.EqualMassJointProof`. The second is
`MeasurableDiagonal.densitySection`, proved here. Its
statement assumes a measurable diagonal on $X$ (`MeasurableEq X`), which
the last step uses.

## Subsets of prescribed volume

For a finite measure $\rho$ on $\mathbb{R}$ whose singletons have
measure zero, `exists_measure_Iic_eq` shows that every value $r$ with
$0<r<\rho(\mathbb{R})$ equals $\rho((-\infty,x])$ for some $x$. The proof
normalizes $\rho$ to the probability measure
$P=\rho(\mathbb{R})^{-1}\rho$ and uses its distribution function
`ProbabilityTheory.cdf P`. The jump of that function at $x$ is
$P(\{x\})=0$ (`StieltjesFunction.measure_singleton`), so its left and
right limits agree and it is continuous. It tends to $0$ at $-\infty$
and to $1$ at $+\infty$. The intermediate value theorem then gives a
point where it equals $r/\rho(\mathbb{R})$.

The lemma `exists_subset_measure_eq` transfers this result to an atomless
measure $\tau$ on a standard Borel space $Y$. For a measurable $K$ with
$\tau(K)<\infty$ and any
$r\le\tau(K)$, there is a measurable $K'\subseteq K$ with $\tau(K')=r$.
Take $K'=\emptyset$ for $r=0$ and $K'=K$ for $r=\tau(K)$. Otherwise
choose a measurable embedding $f:Y\to\mathbb{R}$
(`exists_measurableEmbedding_real`). Apply the previous lemma to the
image $f_*(\tau|_K)$, which has no atoms because $f$ is injective, and
take $K'=K\cap f^{-1}(-\infty,x]$.

## The density section

The proof of `densitySection` follows the steps below.

1. *Sections.* Choose $k:[0,\infty]\to\{\text{subsets of }Y\}$ with
   $k(d(x))\subseteq K$ measurable and $\tau(k(d(x)))=d(x)$ for
   $x\in T$. In the atomless case $k(r)$ comes from
   `exists_subset_measure_eq` (for $r\le\tau(K)$). In the constant case
   $k(r)=K$. Put $B=\{(x,y): x\in T,\ y\in k(d(x))\}$. Then
   $B=\bigcup_{r\in d(T)}(T\cap d^{-1}\{r\})\times k(r)$, a countable
   union of measurable rectangles because $d(T)$ is countable. So $B$
   is measurable, $B\subseteq T\times K$, and its section over $x\in T$
   is $k(d(x))$, of measure $d(x)$.
2. *Projection.* For measurable $s\subseteq X$, Tonelli
   (`Measure.prod_apply`) gives
   $(\mu\otimes\tau)(B\cap(s\times Y))=\int_s \mathbf 1_T(x)\,
   \tau(k(d(x)))\,d\mu=\int_{s\cap T} d\,d\mu=\nu(s\cap T)$, using
   $\nu|_T=d\cdot\mu|_T$. Hence `Prod.fst` maps
   $(\mu\otimes\tau)|_B$ to $\nu|_T$.
3. *Complements.* Taking $s=X$ gives $\nu(T)=(\mu\otimes\tau)(B)$. This
   is finite because $B\subseteq T\times K$ and
   $\mu(T)\tau(K)<\infty$. The total masses agree by hypothesis, so
   `measure_compl` gives $\nu(T^c)=(\mu\otimes\tau)(B^c)$.
   `exists_joint_of_measure_univ_eq` from
   `Langlands.Endoscopy.Weighted.EqualMassJointProof` then gives a
   joint measure $\pi_2$ of $\nu|_{T^c}$ and $(\mu\otimes\tau)|_{B^c}$.
4. *Joint measure.* Let $g(x',y)=(x',(x',y))$ and
   $\pi=g_*\big((\mu\otimes\tau)|_B\big)+\pi_2$. Its first marginal is
   $\nu|_T+\nu|_{T^c}=\nu$ by step 2, and its second marginal is
   $(\mu\otimes\tau)|_B+(\mu\otimes\tau)|_{B^c}=\mu\otimes\tau$.
5. *Almost sure clause.* The set of $q=(x,(x',y))$ with
   $(x\in T\iff(x',y)\in B)$ and $(x\in T\Rightarrow x=x')$ is
   measurable. Here `measurableSet_eq_fun` uses `MeasurableEq X` to
   show measurability of $\{x=x'\}$. So the clause
   can be checked separately for the two summands
   (`ae_add_measure_iff`). On $g(B)$ every point has
   $x=x'\in T$ and $(x',y)\in B$ (`ae_map_iff`, `ae_restrict_iff'`).
   Under $\pi_2$, almost every $q$ has $x\notin T$ and $(x',y)\notin B$,
   because the marginals of $\pi_2$ are restrictions to $T^c$ and $B^c$
   (`MeasurePreserving.quasiMeasurePreserving` and
   `QuasiMeasurePreserving.ae`).

## What fails on an indiscrete space

`Unramified.not_unrestricted_densitySection` disproves the unrestricted
`Unramified.DensitySectionStatement` at universe levels zero. Give
$X=\{0,1\}$ the trivial sigma-algebra and take $T=X$, $K=Y=\mathbb R$,
$\nu=\mu=\delta_1$, $\tau=\delta_0$ and $d=1$. The constant-density
hypothesis holds and both total masses are one. Any joint measure $\pi$
would have mass one by its first marginal, and almost sure agreement
would force $S=\{(x,(x',y)):x\ne x'\}$ to have outer measure zero.

In the product sigma-algebra every measurable set is a preimage under
the projection to $y$. A measurable superset of $S$ contains $(1,(0,y))$
for every $y$, so it is the whole space. In particular `toMeasurable π S`
is the whole space. Its measure equals the outer measure of $S$, giving
the contradiction $1=0$.
