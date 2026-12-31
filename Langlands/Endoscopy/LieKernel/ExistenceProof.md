# Existence and uniqueness of the normalized Fourier kernel

The theorem `Langlands.Endoscopy.LieKernel.kernelExistence` proves
[`KernelExistenceStatement`](Existence.md). For each choice of pairing, character
and coherent measures, exactly one coefficient function satisfies `Kernel.IsKernel`.
The equality is pointwise on the whole product of Lie algebras.

The theorem [`density`](DensityProof.md) proves [`DensityStatement`](Density.md).
It provides an ambient density $d$ against the self-dual measure `dx`
representing the Fourier transform of each regular orbital integral. It vanishes
off the regular pairs, is jointly locally constant at regular pairs and is
invariant in each variable. The construction uses the following results in the
same universe.

- [`cartans`](CartansProof.md) gives a Cartan transversal and positivity of the
  Weyl orders at regular points.
- [`Kernel.converges`](OrbitalConvergence.md) proves convergence of the regular
  orbital integrals by pulling tests back along the closed orbit embedding.
- [`RegularProof.regular`](RegularProof.md) gives local conjugacy of centralizers
  and constancy of the half discriminant near a regular point. It also supplies
  the normalization constants `a, b`, their uniqueness on regular arguments,
  invariance under conjugation of centralizers and local constancy.
- [`orbitMeasures`](OrbitMeasuresProof.md) gives the Haar property for the
  self-dual measures on regular Cartans.
- [`weyl`](WeylProof.md) gives ordinary Weyl integration and its extension to
  invariant integrands locally constant on the regular locus and zero elsewhere.

## Notation

Write $\mathfrak g = \mathfrak g(F)$, $D(z)$ for `lieDiscriminant F z`, and
$|D(z)|^{1/2}$ for `lieDiscriminantFactor F z`. A kernel $P$ is the data
`Kernel.mk B dg m k` of a pairing, a group Haar measure, torus and quotient measures,
and a coefficient function $k$. Only the clauses `zero`, `locallyConstant`,
`invariant`, `represents` and `expansion` of `Kernel.IsKernel` read $k$. The measures
`dx`, `dZ`, the Fourier transform `hat` and the normalized orbital integral `J` do not.
In particular a normalization $(a, b)$ of one kernel is a normalization of every kernel
with the same pairing and measures, and its ambient density is
$\mathrm{density}_N(x, z) = a\, b(z)^{-1} |D(z)|^{-1/2} k(x, z)$.

## Existence

Fix the data $B, dg, m$ with `CoherentMeasures`. Apply `RegularStatement` and
`DensityStatement` to the kernel with zero coefficient. They give a normalization
$N = (a, b)$ and a density $d$. Put

$$
k(x, z) = \frac{b(z)}{a}\, |D(z)|^{1/2}\, d(x, z),
$$

the factor depending on $z$, the integration variable. The theorem
`ExistenceProof.isKernel_of` checks the clauses of `Kernel.IsKernel` for
`Kernel.mk B dg m k`.

- `reductive`, `coherent` are hypotheses. The fields `cartans`, `weyl` come from
  `CartansStatement`, `haar` from `OrbitMeasuresStatement`, `converges` from
  `Kernel.converges` and `integration` from the first half of `WeylStatement`.
  The normalization is $N$ itself.
- The `zero` clause follows because $d$ vanishes off the regular pairs.
- For `locallyConstant`, near a regular pair $(x, z)$, $d$ is constant, and so are $b$ and
  $|D|^{1/2}$ in the second variable, by `RegularStatement`.
- For `invariant`, use $d(gx, hz) = d(x, z)$. If $d(x, z) = 0$ both sides vanish. Otherwise $z$
  and $hz$ are regular, since $d$ vanishes off the regular locus. Then
  $|D(hz)| = |D(z)|$ (`lieDiscriminant_lieEquiv` for the adjoint action), and
  $b(hz) = b(z)$ because conjugation by $h$ carries the stabilizer of $z$ to that of
  $hz$ (`ExistenceProof.sendsTorus_smul`).
- To show `represents`, take any normalization $N'$ of the new kernel.
  `RegularStatement` gives $N'.a = a$ and $N'.b(z) = b(z)$ at regular $z$, so
  $\mathrm{density}_{N'}(x, z) = d(x, z)$ for all $z$ (both sides vanish at singular
  $z$). The clause is then the representation property of $d$.
- For `expansion`, fix a regular $x$. The function $z \mapsto d(x, z)$ is invariant, zero off
  the regular locus, locally constant at regular points, and $f \cdot d(x, \cdot)$ is
  $dx$-integrable. The second half of `WeylStatement` turns
  $\int f(z) d(x, z)\,dz = J(x, \widehat f)$ into the Weyl sum of
  $\frac{b(z)}{a}|D(z)|^{1/2} J(z, f)\, d(x, z) = J(z, f)\, k(x, z)$.

## Uniqueness

The theorem `ExistenceProof.eq_of_isKernel` uses `RegularProof.regular` and
does not require a density hypothesis. Let $k_1, k_2$
satisfy `Kernel.IsKernel` for the same data, and $x, z \in \mathfrak g$. If $x$ or $z$
is not regular, both values are $0$ by the clause `zero`. Let both be regular and $N$ a
normalization of the first kernel, hence of the second. Put
$c = a\, b(z)^{-1} |D(z)|^{-1/2} > 0$ (`ExistenceProof.lieDiscriminantFactor_pos`).
By `locallyConstant` for $k_1, k_2$ (restricted to the second variable,
`ExistenceProof.eventually_snd`) and the local constancy of $b$ and of $|D|^{1/2}$,
there is a neighbourhood of $z$ on which
$\mathrm{density}_N^{(i)}(x, \cdot) = c\, k_i(x, z)$ for $i = 1, 2$. Its translate to
$0$ contains a compact open subgroup $L$ (`CompactOpenExhaustion` of the
finite-dimensional space $\mathfrak g$), so $S = z + L$ is compact, open and closed, and
its indicator $f$ is a test function (`ExistenceProof.indicator_mem`). The left side
$J(x, \widehat f)$ of `represents` does not involve $k_i$, so

$$
dx(S)\, c\, k_1(x, z) = \int f\, \mathrm{density}^{(1)}_N(x, \cdot)\, dx
  = J(x, \widehat f) = \int f\, \mathrm{density}^{(2)}_N(x, \cdot)\, dx
  = dx(S)\, c\, k_2(x, z).
$$

The self-dual measure $dx$ is an additive Haar measure
(`ExistenceProof.dx_isAddHaarMeasure`, from the self-duality of the pairing
character), so $0 < dx(S) < \infty$. Cancelling $dx(S)$ and $c$ gives
$k_1(x, z) = k_2(x, z)$.

## Conclusion

`ExistenceProof.kernelExistence_of_density` applies uniqueness to identify every
coefficient satisfying `Kernel.IsKernel` with the coefficient constructed from $d$.
Applying this implication to [`density`](DensityProof.md) proves `kernelExistence`
in the same universe as the ground field.

This follows the construction and the uniqueness argument of J.-L. Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154, with the
conversion between group measures and self-dual measures of
[the analytic conditions](Analysis.md).
