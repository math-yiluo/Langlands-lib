# Extending a fixed-norm fibre identity

`kpFibreTerm` writes one term of an isolated identity as

\[
  c_x(f)=\mathbf{1}_{d(x)=t}\Big(\prod_{v\in V}\chi_{v,x}(f_v)\Big)a(x).
\]

Here `some i` indexes a member of the covered fibre and `none` indexes the single term on the other side. The scalar $a(x)$ can carry the archimedean trace. Each finite-place distribution is assumed to satisfy `KPCharacterOrZero` for the Haar measure at that place, as do the isotypic and linear lift distributions by `KPFinitePlaceCutoff`.

For the twisted finite-place covers with the prescribed Steinberg defect identity, suppose the unconditional sum of the covered terms equals the single term for all tuples of regular anti-genuine tests. The module gives two sufficient conditions to obtain the same `HasSum` for arbitrary anti-genuine tests.

* `kpFibre_hasSum_of_finite_range` assumes finitely many distinct distributions at each place among indices with $d(x)=t$ and $a(x)\ne 0$. It uses `kpFinitePlace_regularReplacement` at each place on precisely those indices. The other terms vanish regardless of the replacement. All terms are therefore unchanged and the regular identity applies directly.
* `kpFibre_hasSum_of_dominated` assumes a summable real majorant on the covered indices for the absolute values of the terms along all sufficiently late common cutoffs of the chosen tuple. The products converge termwise by `KPCharacterOrZero.tendsto`. The same bound holds at the limit, giving summability. Dominated convergence for series identifies the limit of the sums with the sum of those limits, and the regular identity identifies it with the single term.

Both conditions concern the given spectral family. Individual local convergence alone gives no uniform majorant here.
