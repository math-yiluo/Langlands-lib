# Regular elliptic stabilization of SL₂ with orbital integrals

The module `Langlands.Stabilization.Elliptic.SL2.OrbitalProof` proves
[`OrbitalStatement`](Orbital.md). The theorem `orbital_of_inputs` derives it
from five statements of the Library:

- [`LabesseLanglandsStatement`](LabesseLanglands.md), the regular elliptic sum
  for arbitrary summable weights in determinant coordinates;
- [`ComparisonStatement`](Comparison.md), for the relative Tamagawa factors
  $\tau(G)=1$ and $\tau(T)=2$;
- [`RealizationStatement`](Realization.md), for the existence of a torus model
  for every nonsquare;
- [`StrongIndexStatement`](StrongIndex.md), for the bijection between nonsplit
  traces and strongly regular classes with a rational point;
- [`RegularOrbitFinitenessStatement`](../RegularOrbitFiniteness.md), for the
  finiteness of strongly regular orbits meeting a compact set.

The theorem `orbital` proves `OrbitalStatement` by applying
`orbital_of_inputs` to the Library's proofs of these five statements:
`labesseLanglands` ([`SL2.LabesseLanglandsProof`](LabesseLanglandsProof.md)),
`normOne_comparison` ([`SL2.ComparisonProof`](ComparisonProof.md)),
`realization` ([`SL2.RealizationProof`](RealizationProof.md)), `strongIndex`
([`SL2.StrongIndexProof`](StrongIndexProof.md)) and `regularOrbitFiniteness`
([`RegularOrbitFinitenessProof`](../RegularOrbitFinitenessProof.md)). The
sections below describe the proof of `orbital_of_inputs`.

Fix a number field $F$, presentations $p$, a trace index $I$, measures
$dg$ and orbital data $M$. Write $O_t(a)$ for the orbital integral of $f$ at
the chosen representative of the adelic class $a$ above the trace $t$, and
$R_t(c)$ for the one at the diagonal image of the chosen representative of
the rational class $c$.

## Rational and adelic representatives

`orbitalValue_eq_of_isConj` shows that conjugate points of the locus have equal
orbital integrals. It repeats the argument of the module
`Langlands.Stabilization.Elliptic.AdelicRegroupingProof`, whose version is
private there: with the
identity twist, `CentralizerMeasuresConjugate` transports the centralizer
measure, `isCompatible_map_twistedConj` and `IsCompatible.unique` identify the
transported quotient measure with the chosen one, and
`twistedOrbitalIntegral_map_conj` changes variables. The diagonal image of
the representative of $c$ and the representative of its localization have the
same adelic conjugacy class, so `OrbitalData.diagonal_eq` gives
$R_t(c)=O_t(\mathrm{loc}\,c)$. This is the second conclusion of the statement.

## Finite support

If $O_t(a)\ne0$, the integrand does not vanish identically on the orbit, so
some conjugate $g^{-1}xg$ of the representative $x$ lies in the support of
$f$ (`exists_conj_mem_support`). The bijection of `StrongIndexStatement` takes
$t$ to a strongly regular class $z$ with geometric class $I.\mathrm{cl}(t)$,
and for the trivial inner twisting the image of $z$ is its geometric class
(`refl_image`). Hence $(z,a)$ is an orbit pair of the trivial inner
identification of $\mathrm{SL}_2$, which is connected reductive by
`GroupScheme.SpecialLinear.isConnectedReductive`, and the orbit $a$ meets the
compact set $\operatorname{tsupport} f$. By `RegularOrbitFinitenessStatement`
these pairs form a finite set. The map $(t,a)\mapsto(t,a)$ into
$\text{traces}\times\text{conjugacy classes}$ is injective and its image of the
support lies in the image of that finite set, so
`OrbitalData.value_support_finite` gives the first conclusion.

## The torus terms

`labels_nonempty_of_labesseLanglands` shows that every regular torus point $z$ has labelling rules.
Apply `LabesseLanglandsStatement` to the zero weight: it has a unique family of
torus terms. Without labelling rules at $z$, the condition `HasTorusTerms` at
$z$ is empty, so increasing the term at $z$ by one would give a second family.

Given $h$ matching $f$ on the tori, each $z$ has labelling rules $L$, and the
matching identity writes the torus value at $z$ as a sum of signs times
$O_{\mathrm{tr}(z)}(a)$. It vanishes unless $\mathrm{tr}(z)$ is the trace of a
point of the finite support of $O$. Every fibre of the trace map has two
elements (`TraceIndex.card`), so `torusValue_support_finite` gives finite
support of the torus values.

## The stabilization with general volume factors

Let $V$ be measures on the tori, with $v(t)$ the volume at the trace $t$.
`traceVolume_tr` shows $v(\mathrm{tr}(z))=\operatorname{vol}(V_E)$ for $z$ in
the torus of $E$, since both points of a fibre lie in the same field
(`TraceIndex.fibre`). In `elliptic_eq` the weight is
$W_b(a)=v(t)\,O_t(a)$ when $b=I.\mathrm{cl}(t)$, extended by zero to the
other geometric classes (`extendWeights`; `extendWeights_cl` and
`extendWeights_apply` evaluate it). Its support lies in the finite support of
$O$, so it is summable. The family
$U(z)=v(\mathrm{tr}(z))\,h(z)$ of torus values satisfies `HasTorusTerms`:
reindex the adelic classes of $\mathrm{geometric}(z)$ by `TraceIndex.atPoint`
and apply the matching identity. Now `LabesseLanglandsStatement` gives
$\iota(E)=1/4$ for each datum and

$$
  \sum_t \mathrm{rationalMass}_W(t) =
  \frac12\sum_t \mathrm{stableMass}_W(t) + \sum_E \iota(E)\sum_z U(z).
$$

By the first section $\mathrm{rationalMass}_W(t)=v(t)\sum_c R_t(c)$, whose sum
over $t$ is `OrbitalData.elliptic`. The stable mass is $v(t)$ times the stable
orbital sum of $f$, equal to that of $f_0$ by hypothesis, and
$\sum_z U(z)=\operatorname{vol}(V_E)\sum_z h(z)$. Constant factors leave
`tsum` by `tsum_mul_left`, which needs no summability over $\mathbb C$.

## The Tamagawa normalization

Under the Kottwitz and Ono normalizations, `covolumes_eq` takes for each
quadratic field $E$ a torus model from `RealizationStatement`. The relative
factors of `ComparisonStatement` give
$\operatorname{vol}(dg)=\tau_1(\text{centre})=\tau(G)=1$ and
$\operatorname{vol}(V_E)=\tau_1(\text{torus})=\tau(T)=2$. Every number field has
a quadratic extension: an element of a nonzero prime $P$ of the ring of
integers outside $P^2$ is not a square (`exists_not_isSquare`), and adjoining a
square root of it in the algebraic closure gives a field of degree two
(`quadratics_nonempty_of_not_isSquare`, `quadratics_nonempty`). So the
equality $\operatorname{vol}(dg)=1$ holds. Then $v(t)=2$ for every trace, and
the general formula becomes the normalized one.
